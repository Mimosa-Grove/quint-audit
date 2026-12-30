(* quint-audit test suite: decoder, checks, qcalc/rundisc mirrors, report. *)

open Quint_audit

let read_file path =
  let ic = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in_noerr ic)
    (fun () ->
      let n = in_channel_length ic in
      really_input_string ic n)

let failf fmt = Printf.ksprintf (fun s -> Alcotest.fail s) fmt

let fixture_dir = "fixtures"

let source_index_of_map map =
  match map with
  | `Assoc fs -> (
      match List.assoc_opt "sourceIndex" fs with
      | Some (`Assoc sfs) -> (
          match List.assoc_opt "0" sfs with
          | Some (`String s) -> s
          | _ -> failf "fixture map has no sourceIndex.0 string")
      | _ -> failf "fixture map has no sourceIndex object")
  | _ -> failf "fixture map is not an object"

type raw_fixture = { ir : Yojson.Safe.t; map : Yojson.Safe.t; source : string; path : string }

let raw_fixture name =
  let source = read_file (Filename.concat fixture_dir ("specs/" ^ name ^ ".qnt")) in
  let ir = Yojson.Safe.from_file (Filename.concat fixture_dir ("ir/" ^ name ^ ".json")) in
  let map = Yojson.Safe.from_file (Filename.concat fixture_dir ("ir/" ^ name ^ "-map.json")) in
  { ir; map; source; path = source_index_of_map map }

let decode_raw r =
  Ir_decode.decode_program ~ir:r.ir ~map:r.map ~source_path:r.path ~source_text:r.source

let decode_fixture name =
  match decode_raw (raw_fixture name) with
  | Ok program -> program
  | Error error ->
      failf "fixture %s failed to decode: %s" name
        (Ir_decode.describe_error ~source:name error)

let context program =
  match program.Ir.modules with
  | [ m ] ->
      let symbols = Symbols.build ~resolution:program.Ir.resolution m in
      Checks.{ program; module_ = m; symbols }
  | _ -> failf "fixture is not single-module"

let run_checks program = Checks.run_ir_checks (context program)

let findings_for check program =
  List.filter (fun f -> f.Finding.check = check) (run_checks program)

let has_substring haystack needle =
  let n = String.length needle and h = String.length haystack in
  let rec go i =
    if i + n > h then false
    else if String.sub haystack i n = needle then true
    else go (i + 1)
  in
  n = 0 || go 0

let check_has_substring label needle s =
  Alcotest.(check bool) label true (has_substring s needle)

let count_severity severity findings =
  List.length (List.filter (fun f -> f.Finding.severity = severity) findings)

(* ---------- JSON mutation helpers for decoder tests ---------- *)

let assoc_field name = function
  | `Assoc fs -> (
      match List.assoc_opt name fs with
      | Some v -> v
      | None -> failf "missing JSON field %s" name)
  | _ -> failf "expected a JSON object for field %s" name

let replace_field name value = function
  | `Assoc fs -> `Assoc ((name, value) :: List.remove_assoc name fs)
  | _ -> failf "expected a JSON object to replace %s" name

let module0 ir =
  match assoc_field "modules" ir with
  | `List (m :: _) -> m
  | _ -> failf "expected a non-empty modules array"

let replace_module0 m ir =
  match assoc_field "modules" ir with
  | `List (_ :: rest) -> replace_field "modules" (`List (m :: rest)) ir
  | _ -> failf "expected a non-empty modules array"

let declarations m = match assoc_field "declarations" m with `List ds -> ds | _ -> failf "declarations"

let replace_declarations ds m = replace_field "declarations" (`List ds) m

let declaration_named name ir =
  match List.find_opt (fun d -> assoc_field "name" d = `String name) (declarations (module0 ir)) with
  | Some d -> d
  | None -> failf "no declaration named %s" name

let replace_declaration name f ir =
  let m = module0 ir in
  let ds = declarations m in
  let ds = List.map (fun d -> if assoc_field "name" d = `String name then f d else d) ds in
  replace_module0 (replace_declarations ds m) ir

let map_entry_id ir name = assoc_field "id" (declaration_named name ir)

let entry_key ir name =
  match map_entry_id ir name with `Int i -> string_of_int i | _ -> failf "declaration id is not an int"

let map_entries map = assoc_field "map" map

let replace_map_entry key value map =
  replace_field "map" (replace_field key value (map_entries map)) map

let entry_of_key key map = assoc_field key (map_entries map)

let first_table_entry ir =
  match assoc_field "table" ir with
  | `Assoc fs -> (
      match
        List.find_opt
          (fun (_, v) ->
            match v with `Assoc efs -> List.mem_assoc "name" efs | _ -> false)
          fs
      with
      | Some entry -> entry
      | None -> failf "no named table entry")
  | _ -> failf "table is not an object"

let replace_table_entry key value ir =
  replace_field "table" (replace_field key value (assoc_field "table" ir)) ir

(* ---------- decoder-mirror helpers ---------- *)

let expect_decode label result =
  match result with
  | Ok program -> program
  | Error error ->
      failf "%s: expected decode, got %s" label
        (Ir_decode.describe_error ~source:"test" error)

let expect_refuse label result =
  match result with
  | Ok _ -> failf "%s: expected a refusal, got Ok" label
  | Error _ -> ()

let add_source path map =
  let si = assoc_field "sourceIndex" map in
  replace_field "sourceIndex" (replace_field "1" (`String path) si) map

let set_span_source key src map =
  match entry_of_key key map with
  | `List [ _; start; finish ] ->
      replace_map_entry key (`List [ `Int src; start; finish ]) map
  | _ -> failf "span %s is not a three-element list" key

let set_span_end key index map =
  match entry_of_key key map with
  | `List [ src; start; `Assoc efs ] ->
      let finish =
        `Assoc (("index", `Int index) :: List.remove_assoc "index" efs)
      in
      replace_map_entry key (`List [ src; start; finish ]) map
  | _ -> failf "span %s has no object end position" key

(* The map carries the caller's path form, and the fixtures record the relative
   forward-slash form (test/fixtures/README.md). Filename.concat would emit a
   platform separator here and change the value the source-attribution cells
   assert about, because the finding echoes the map's path verbatim. *)
let imported_spec name = fixture_dir ^ "/specs/" ^ name ^ ".qnt"

let last_brace_offset name =
  let s = read_file (imported_spec name) in
  let rec go i =
    if i < 0 then failf "fixture %s has no closing brace" name
    else if s.[i] = '}' then i
    else go (i - 1)
  in
  go (String.length s - 1)

let module_key ir =
  match assoc_field "id" (module0 ir) with
  | `Int i -> string_of_int i
  | _ -> failf "module id is not an int"

(* ---------- sha256 ---------- *)

let test_sha256 () =
  Alcotest.(check string) "empty"
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    (Sha256.digest_bytes "");
  Alcotest.(check string) "abc"
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    (Sha256.digest_bytes "abc");
  Alcotest.(check string) "long"
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    (Sha256.digest_bytes
       "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")

(* ---------- decoder ---------- *)

let expect_error label pred = function
  | Ok _ -> failf "%s: expected a decode error, got Ok" label
  | Error error -> if not (pred error) then failf "%s: unexpected error %s" label (Ir_decode.describe_error ~source:"test" error)

let test_decode_clean () =
  let program = decode_fixture "clean" in
  Alcotest.(check int) "one module" 1 (List.length program.Ir.modules);
  let m = List.hd program.Ir.modules in
  Alcotest.(check string) "module name" "Clean" m.Ir.module_name;
  Alcotest.(check bool) "declarations present" true (List.length m.Ir.declarations > 0)

let test_decode_unknown_preserved () =
  let raw = raw_fixture "clean" in
  let mutate = function
    | `Assoc fs -> `Assoc (List.map (fun (k, v) -> if k = "kind" then (k, `String "futureKind") else (k, v)) fs)
    | other -> other
  in
  let ir =
    replace_declaration "bound"
      (fun d -> replace_field "expr" (mutate (assoc_field "expr" d)) d)
      raw.ir
  in
  let raw = { raw with ir } in
  match decode_raw raw with
  | Error error -> failf "unknown node refused: %s" (Ir_decode.describe_error ~source:"test" error)
  | Ok program ->
      let d = List.find (fun (d : Ir.declaration) -> d.Ir.name = "bound") (List.hd program.Ir.modules).Ir.declarations in
      (match d.Ir.body with
      | Some (Ir.Unknown { kind; _ }) -> Alcotest.(check string) "unknown kind preserved" "futureKind" kind
      | _ -> failf "expected an Unknown body for bound");
      let findings = findings_for Finding.QP001 program in
      Alcotest.(check int) "unknown reports one info" 1 (count_severity Finding.Info findings)

let test_decode_missing_field () =
  let raw = raw_fixture "clean" in
  let m = module0 raw.ir in
  let ds = declarations m in
  let first = List.hd ds in
  let first = `Assoc (List.remove_assoc "name" (match first with `Assoc fs -> fs | _ -> [])) in
  let ir = replace_module0 (replace_declarations (first :: List.tl ds) m) raw.ir in
  expect_error "missing name"
    (function
      | Ir_decode.Missing_field { path; _ } ->
          has_substring path "modules[0].declarations[0].name"
      | _ -> false)
    (decode_raw { raw with ir })

let test_decode_wrong_type () =
  let raw = raw_fixture "clean" in
  let m = module0 raw.ir in
  let ir = replace_module0 (replace_field "id" (`String "not-a-number") m) raw.ir in
  expect_error "module id type"
    (function
      | Ir_decode.Wrong_type { path; expected; _ } ->
          has_substring path "modules[0].id" && expected = "number"
      | _ -> false)
    (decode_raw { raw with ir })

let test_decode_empty_modules () =
  let raw = raw_fixture "clean" in
  let ir = replace_field "modules" (`List []) raw.ir in
  expect_error "empty modules"
    (function Ir_decode.Empty_collection { path; _ } -> path = "modules" | _ -> false)
    (decode_raw { raw with ir })

let test_decode_errors_array () =
  let raw = raw_fixture "clean" in
  let ir = replace_field "errors" (`List [ `Assoc [ ("explanation", `String "boom") ] ]) raw.ir in
  expect_error "errors non-empty"
    (function Ir_decode.Parse_failed { errors; _ } -> errors <> `List [] | _ -> false)
    (decode_raw { raw with ir })

let test_decode_stage () =
  let raw = raw_fixture "clean" in
  let ir = replace_field "stage" (`String "typechecking") raw.ir in
  expect_error "stage"
    (function Ir_decode.Invalid_value { path; _ } -> path = "stage" | _ -> false)
    (decode_raw { raw with ir })

let test_decode_non_ascii () =
  let raw = raw_fixture "clean" in
  let source = raw.source ^ "caf\xc3\xa9" in
  expect_error "non-ascii"
    (function Ir_decode.Non_ascii { offset } -> offset = String.length raw.source + 3 | _ -> false)
    (decode_raw { raw with source });
  (* The ASCII precondition is widened to every source the map names. *)
  let tmp = Filename.temp_file "quint-audit-import" ".qnt" in
  let oc = open_out_bin tmp in
  output_string oc "x\xc3\xa9";
  close_out oc;
  Fun.protect
    ~finally:(fun () -> Sys.remove tmp)
    (fun () ->
      let key = entry_key raw.ir "bound" in
      let map =
        raw.map |> add_source tmp |> set_span_source key 1 |> set_span_end key 1
      in
      expect_error "imported non-ascii"
        (function
          | Ir_decode.Source_non_ascii { offset; _ } -> offset = 1
          | _ -> false)
        (decode_raw { raw with map }))

let test_decode_span_missing () =
  let raw = raw_fixture "clean" in
  let key = entry_key raw.ir "bound" in
  let map = replace_field "map" (`Assoc (List.remove_assoc key (match map_entries raw.map with `Assoc fs -> fs | _ -> []))) raw.map in
  expect_error "span missing"
    (function Ir_decode.Span_missing { node = _; source = _ } -> true | _ -> false)
    (decode_raw { raw with map })

let test_decode_span_invalid () =
  let raw = raw_fixture "clean" in
  let key = entry_key raw.ir "bound" in
  let broken =
    match entry_of_key key raw.map with
    | `List [ idx; start; _finish ] -> `List [ idx; start; `Assoc [ ("line", `Int 0); ("col", `Int 0); ("index", `Int 0) ] ]
    | _ -> failf "unexpected map entry"
  in
  expect_error "span invalid"
    (function Ir_decode.Span_invalid { node = _; reason = _ } -> true | _ -> false)
    (decode_raw { raw with map = replace_map_entry key broken raw.map })

let test_decode_module_brace () =
  let raw = raw_fixture "clean" in
  let module_id = match assoc_field "id" (module0 raw.ir) with `Int i -> string_of_int i | _ -> failf "module id" in
  let broken =
    match entry_of_key module_id raw.map with
    | `List [ idx; _start; _finish ] -> `List [ idx; `Assoc [ ("line", `Int 0); ("col", `Int 0); ("index", `Int 0) ]; `Assoc [ ("line", `Int 0); ("col", `Int 0); ("index", `Int 0) ] ]
    | _ -> failf "unexpected module map entry"
  in
  expect_error "module brace"
    (function Ir_decode.Span_invalid { node = _; reason = _ } -> true | _ -> false)
    (decode_raw { raw with map = replace_map_entry module_id broken raw.map })

let test_decode_source_index_mismatch () =
  let raw = raw_fixture "clean" in
  expect_error "sourceIndex mismatch"
    (function Ir_decode.Invalid_value { path; _ } -> path = "sourceIndex.0" | _ -> false)
    (decode_raw { raw with path = "/different/path.qnt" })

let test_decode_duplicate_name () =
  let raw = raw_fixture "clean" in
  let m = module0 raw.ir in
  let ds = declarations m in
  let name0 = assoc_field "name" (List.hd ds) in
  let ds = List.mapi (fun i d -> if i = 1 then replace_field "name" name0 d else d) ds in
  let ir = replace_module0 (replace_declarations ds m) raw.ir in
  expect_error "duplicate name"
    (function Ir_decode.Invalid_value { reason; _ } -> has_substring reason "duplicate" | _ -> false)
    (decode_raw { raw with ir })

(* A malformed table entry is a decode failure, never a silent
   skip: the table is a consumed field. *)
let test_decode_table_bad_entry () =
  let raw = raw_fixture "clean" in
  let key, _ = first_table_entry raw.ir in
  let ir = replace_table_entry key (`String "not-an-object") raw.ir in
  expect_error "table entry type"
    (function
      | Ir_decode.Wrong_type { path; expected; _ } ->
          has_substring path ("table." ^ key) && expected = "object"
      | _ -> false)
    (decode_raw { raw with ir })

let test_decode_table_missing_name () =
  let raw = raw_fixture "clean" in
  let key, entry = first_table_entry raw.ir in
  let stripped =
    match entry with
    | `Assoc fs -> `Assoc (List.remove_assoc "name" fs)
    | _ -> failf "named entry is not an object"
  in
  let ir = replace_table_entry key stripped raw.ir in
  expect_error "table entry name"
    (function
      | Ir_decode.Missing_field { path; _ } -> path = "table." ^ key ^ ".name"
      | _ -> false)
    (decode_raw { raw with ir })

(* ---------- the decode contract mirror ----------

   These fixtures assert spec/irdecode.qnt at the decoder boundary. The
   source-map cases are EXPECTED-DECODE / EXPECTED-REFUSE per the contract;
   the imported-span and module-extent shapes are refusals by design. *)

let test_decode_imported_span_past_main_length () =
  let raw = raw_fixture "clean" in
  let key = entry_key raw.ir "bound" in
  let own_end = last_brace_offset "imported_ok" in
  let map =
    raw.map
    |> add_source (imported_spec "imported_ok")
    |> set_span_source key 1
    |> set_span_end key own_end
  in
  ignore
    (expect_decode "imported span past the main length"
       (decode_raw { raw with map }));
  (* A named source that cannot be read is refused loudly with its path. *)
  let missing =
    raw.map
    |> add_source "/nonexistent/imported-missing.qnt"
    |> set_span_source key 1
    |> set_span_end key 10
  in
  expect_error "named source absent"
    (function
      | Ir_decode.Source_unreadable { path; _ } -> has_substring path "imported-missing"
      | _ -> false)
    (decode_raw { raw with map = missing })

let test_decode_imported_span_past_own_source () =
  let raw = raw_fixture "clean" in
  let key = entry_key raw.ir "bound" in
  let map =
    raw.map
    |> add_source (imported_spec "imported_short")
    |> set_span_source key 1
    |> set_span_end key 300
  in
  expect_refuse "imported span past its own source" (decode_raw { raw with map });
  (* A span naming a source the map does not resolve is malformed too. *)
  let unknown_source =
    raw.map
    |> add_source (imported_spec "imported_short")
    |> set_span_source key 2
    |> set_span_end key 100
  in
  expect_refuse "span names an unmapped source"
    (decode_raw { raw with map = unknown_source })

let test_decode_imported_span_in_both_ranges () =
  let raw = raw_fixture "clean" in
  let key = entry_key raw.ir "bound" in
  let map =
    raw.map
    |> add_source (imported_spec "imported_ok")
    |> set_span_source key 1
    |> set_span_end key 300
  in
  ignore
    (expect_decode "imported span inside both ranges" (decode_raw { raw with map }))

let test_decode_module_imported_brace () =
  let raw = raw_fixture "clean" in
  let key = module_key raw.ir in
  let own_end = last_brace_offset "imported_ok" in
  let map =
    raw.map
    |> add_source (imported_spec "imported_ok")
    |> set_span_source key 1
    |> set_span_end key own_end
  in
  ignore
    (expect_decode "imported module end at its own brace"
       (decode_raw { raw with map }))

let test_decode_module_wrong_source_brace () =
  let raw = raw_fixture "clean" in
  let key = module_key raw.ir in
  (* 481 is the clean file's closing brace; it is past the short imported
     file's length, so the main byte must not be used. *)
  let map =
    raw.map
    |> add_source (imported_spec "imported_short")
    |> set_span_source key 1
    |> set_span_end key 481
  in
  expect_refuse "module end uses the main file's brace"
    (decode_raw { raw with map })

let test_decode_main_span_past_own_source () =
  let raw = raw_fixture "clean" in
  let key = entry_key raw.ir "bound" in
  let map = set_span_end key 500 raw.map in
  expect_refuse "main span past its own source" (decode_raw { raw with map })

(* i_span_refusal_set: a span is refused exactly when it is malformed. *)
let test_decode_span_refusal_set () =
  let raw = raw_fixture "clean" in
  let key = entry_key raw.ir "bound" in
  ignore (expect_decode "a valid span decodes" (decode_raw raw));
  expect_refuse "unknown source"
    (decode_raw { raw with map = raw.map |> set_span_source key 3 });
  expect_refuse "unordered range"
    (decode_raw { raw with map = raw.map |> set_span_end key 0 });
  expect_refuse "past its own source"
    (decode_raw { raw with map = raw.map |> set_span_end key 500 })

let test_declaration_const_is_nonsubject () =
  let program = decode_fixture "clean" in
  Alcotest.(check bool) "const is not a census subject" false
    (List.exists
       (fun (d : Ir.declaration) -> d.Ir.name = "LIMIT")
       (Checks.vals (context program)))

let test_declaration_var_is_nonsubject () =
  let program = decode_fixture "clean" in
  Alcotest.(check bool) "var is not a census subject" false
    (List.exists
       (fun (d : Ir.declaration) -> d.Ir.name = "x")
       (Checks.vals (context program)))

let test_declaration_typedef_is_nonsubject () =
  let program = decode_fixture "clean" in
  Alcotest.(check bool) "typedef is not a census subject" false
    (List.exists
       (fun (d : Ir.declaration) -> d.Ir.name = "Role")
       (Checks.vals (context program)))

let test_declaration_def_is_subject () =
  let program = decode_fixture "clean" in
  Alcotest.(check bool) "def val is a reporting subject" true
    (List.exists
       (fun (d : Ir.declaration) -> d.Ir.name = "bound")
       (Checks.vals (context program)))

let test_decode_import_declaration () =
  let raw = raw_fixture "clean" in
  let id =
    match assoc_field "id" (declaration_named "LIMIT" raw.ir) with
    | `Int i -> i
    | _ -> failf "const id is not an int"
  in
  let replacement =
    `Assoc
      [
        ("id", `Int id);
        ("kind", `String "import");
        ("protoName", `String "Clean");
        ("qualifiedName", `String "c");
      ]
  in
  let ir = replace_declaration "LIMIT" (fun _ -> replacement) raw.ir in
  let program =
    expect_decode "import declaration decodes" (decode_raw { raw with ir })
  in
  let base = List.length (Checks.vals (context (decode_fixture "clean"))) in
  Alcotest.(check int) "import adds no census subject" base
    (List.length (Checks.vals (context program)));
  (* Two nameless imports in one module decode: the name field is not a
     duplicate-name or a schema requirement for a carried non-subject. *)
  let second_id =
    match assoc_field "id" (declaration_named "bound" raw.ir) with
    | `Int i -> i
    | _ -> failf "bound id is not an int"
  in
  let second =
    `Assoc
      [
        ("id", `Int second_id);
        ("kind", `String "import");
        ("protoName", `String "Other");
      ]
  in
  let ir =
    let m = module0 raw.ir in
    let ds = declarations m in
    let swapped =
      List.map
        (fun d ->
          match assoc_field "id" d with
          | `Int i when i = id -> replacement
          | `Int i when i = second_id -> second
          | _ -> d)
        ds
    in
    replace_module0 (replace_declarations swapped m) raw.ir
  in
  ignore
    (expect_decode "two nameless imports decode" (decode_raw { raw with ir }))

let test_decode_instance_declaration () =
  let raw = raw_fixture "clean" in
  let id =
    match assoc_field "id" (declaration_named "LIMIT" raw.ir) with
    | `Int i -> i
    | _ -> failf "const id is not an int"
  in
  let replacement =
    `Assoc
      [
        ("id", `Int id);
        ("kind", `String "instance");
        ("identityOverride", `Bool false);
        ("protoName", `String "Clean");
        ("overrides", `List []);
      ]
  in
  let ir = replace_declaration "LIMIT" (fun _ -> replacement) raw.ir in
  let program =
    expect_decode "instance declaration decodes" (decode_raw { raw with ir })
  in
  let base = List.length (Checks.vals (context (decode_fixture "clean"))) in
  Alcotest.(check int) "instance adds no census subject" base
    (List.length (Checks.vals (context program)))

let test_decode_assume_declaration () =
  let raw = raw_fixture "clean" in
  let ir =
    replace_declaration "bound"
      (fun d ->
        `Assoc
          [
            ("id", assoc_field "id" d);
            ("kind", `String "assume");
            ("name", `String "bound");
            ("assumption", assoc_field "expr" d);
          ])
      raw.ir
  in
  let program =
    expect_decode "assume declaration decodes" (decode_raw { raw with ir })
  in
  Alcotest.(check bool) "assume is not a census subject" false
    (List.exists
       (fun (d : Ir.declaration) -> d.Ir.name = "bound")
       (Checks.vals (context program)))

let test_decode_future_declaration () =
  let raw = raw_fixture "clean" in
  let ir =
    replace_declaration "bound"
      (fun d -> replace_field "kind" (`String "futureKind") d)
      raw.ir
  in
  let program =
    expect_decode "unknown declaration kind decodes as a non-subject"
      (decode_raw { raw with ir })
  in
  Alcotest.(check bool) "future kind is not a census subject" false
    (List.exists
       (fun (d : Ir.declaration) -> d.Ir.name = "bound")
       (Checks.vals (context program)));
  (* The coverage gap stays visible as an info coverage row (QP005, the
     neutral label - the row claims no ownership). *)
  let infos = findings_for Finding.QP005 program in
  Alcotest.(check bool) "unknown kind reports an info coverage gap" true
    (List.exists
       (fun (f : Finding.finding) ->
         f.Finding.severity = Finding.Info
         && has_substring f.Finding.message "outside the measured set"
         && f.Finding.owner = None)
       infos)

(* i_known_kind_decodes: every kind the pinned parser emits decodes. *)
let test_decode_known_kind_decodes () =
  let program = decode_fixture "clean" in
  let kinds =
    List.concat_map
      (fun (m : Ir.module_) ->
        List.map
          (fun (d : Ir.declaration) -> Ir.string_of_decl_kind d.Ir.kind)
          m.Ir.declarations)
      program.Ir.modules
  in
  List.iter
    (fun kind ->
      Alcotest.(check bool) (kind ^ " decodes") true (List.mem kind kinds))
    [ "const"; "var"; "typedef"; "def" ]

(* ---------- qcalc ---------- *)

let next_id = ref 0

let new_id () =
  incr next_id;
  !next_id

let name s = Ir.Name { id = new_id (); name = s }
let boolean b = Ir.Bool { id = new_id (); value = b }
let unknown k = Ir.Unknown { id = new_id (); kind = k; raw = `Null }
let app op args = Ir.App { id = new_id (); opcode = op; args }

let result_string = Qcalc.string_of_result

let test_qcalc_pool () =
  let x = name "x" and y = name "y" in
  let cases =
    [
      ("implies tautology", app Ir.Implies [ x; x ], Qcalc.Const_true);
      ("and not", app Ir.And [ x; app Ir.Not [ x ] ], Qcalc.Const_false);
      ("or not", app Ir.Or [ x; app Ir.Not [ x ] ], Qcalc.Const_true);
      ("or true", app Ir.Or [ boolean true; x ], Qcalc.Const_true);
      ("and false", app Ir.And [ boolean false; x ], Qcalc.Const_false);
      ("implies literals", app Ir.Implies [ boolean true; boolean false ], Qcalc.Const_false);
      ("iff not", app Ir.Iff [ x; app Ir.Not [ x ] ], Qcalc.Const_false);
      ("or xy", app Ir.Or [ x; y ], Qcalc.Varies);
      ("and xy", app Ir.And [ x; y ], Qcalc.Varies);
      ("eq identity", app Ir.Eq [ x; x ], Qcalc.Const_true);
      ("eq distinct", app Ir.Eq [ name "x"; name "y" ], Qcalc.Varies);
      ( "eq node identity",
        app Ir.Eq
          [ app Ir.Or [ name "x"; name "y" ]; app Ir.Or [ name "x"; name "y" ] ],
        Qcalc.Const_true );
      ( "eq node distinct",
        app Ir.Eq
          [ app Ir.Or [ name "x"; name "y" ]; app Ir.And [ name "x"; name "y" ] ],
        Qcalc.Varies );
      ("neq identity", app Ir.Neq [ x; x ], Qcalc.Const_false);
      ("implies nodes", app Ir.Implies [ app Ir.Or [ x; y ]; app Ir.Or [ x; y ] ], Qcalc.Const_true);
      ("wrap top", app Ir.Or [ name "x"; name "y" ], Qcalc.Varies);
    ]
  in
  List.iter (fun (label, body, expected) ->
      Alcotest.(check string) label (result_string expected) (result_string (Qcalc.classify body)))
    cases

let test_qcalc_spines () =
  Alcotest.(check bool) "spine and refused" true
    (match Qcalc.classify (app Ir.And [ unknown "spine"; name "x" ]) with Qcalc.Refused _ -> true | _ -> false);
  Alcotest.(check bool) "spine eq refused even when identical" true
    (match Qcalc.classify (app Ir.Eq [ unknown "spine"; unknown "spine" ]) with Qcalc.Refused _ -> true | _ -> false)

let gen_bool_expr =
  let leaf =
    QCheck.Gen.(oneof [ map boolean bool; map name (oneof [ return "x"; return "y"; return "z" ]) ])
  in
  let rec gen_expr depth =
    if depth <= 0 then leaf
    else
      QCheck.Gen.oneof_weighted
        [
          (2, leaf);
          (1, QCheck.Gen.map boolean QCheck.Gen.bool);
          (2, QCheck.Gen.map (fun a -> app Ir.Not [ a ]) (gen_expr (depth - 1)));
          (3, QCheck.Gen.map2 (fun a b -> app Ir.And [ a; b ]) (gen_expr (depth - 1)) (gen_expr (depth - 1)));
          (3, QCheck.Gen.map2 (fun a b -> app Ir.Or [ a; b ]) (gen_expr (depth - 1)) (gen_expr (depth - 1)));
          (2, QCheck.Gen.map2 (fun a b -> app Ir.Implies [ a; b ]) (gen_expr (depth - 1)) (gen_expr (depth - 1)));
          (2, QCheck.Gen.map2 (fun a b -> app Ir.Iff [ a; b ]) (gen_expr (depth - 1)) (gen_expr (depth - 1)));
          (1, QCheck.Gen.map2 (fun a b -> app Ir.Eq [ a; b ]) (gen_expr (depth - 1)) (gen_expr (depth - 1)));
          (1, QCheck.Gen.map2 (fun a b -> app Ir.Neq [ a; b ]) (gen_expr (depth - 1)) (gen_expr (depth - 1)));
        ]
  in
  QCheck.Gen.(int_range 0 3 >>= fun depth -> gen_expr depth)

let rec eval_concrete env (e : Ir.expr) =
  match e with
  | Ir.Bool { value; _ } -> value
  | Ir.Name { name; _ } -> (
      match List.assoc_opt name env with
      | Some v -> v
      | None -> failf "unbound variable %s in concrete evaluator" name)
  | Ir.App { opcode = Ir.And; args; _ } -> List.for_all (eval_concrete env) args
  | Ir.App { opcode = Ir.Or; args; _ } -> List.exists (eval_concrete env) args
  | Ir.App { opcode = Ir.Not; args = [ a ]; _ } -> not (eval_concrete env a)
  | Ir.App { opcode = Ir.Implies; args = [ a; b ]; _ } ->
      (not (eval_concrete env a)) || eval_concrete env b
  | Ir.App { opcode = Ir.Iff; args = [ a; b ]; _ } ->
      eval_concrete env a = eval_concrete env b
  | Ir.App { opcode = Ir.Eq; args = [ a; b ]; _ } ->
      eval_concrete env a = eval_concrete env b
  | Ir.App { opcode = Ir.Neq; args = [ a; b ]; _ } ->
      eval_concrete env a <> eval_concrete env b
  | _ -> failf "concrete evaluator met an unsupported node"

let assignments vars =
  let rec go = function
    | [] -> [ [] ]
    | v :: rest ->
        List.concat_map
          (fun tail -> [ (v, true) :: tail; (v, false) :: tail ])
          (go rest)
  in
  go vars

let generated_vars = [ "x"; "y"; "z" ]

let prop_exhaustive =
  QCheck.Test.make ~count:300 ~name:"qcalc i_exhaustive: no refusal on modelled bodies"
    QCheck.(make ~print:Qcalc.canonical_string gen_bool_expr)
    (fun e -> match Qcalc.classify e with Qcalc.Refused _ -> false | _ -> true)

let prop_sound_true =
  QCheck.Test.make ~count:300 ~name:"qcalc i_sound_true: const-true is true everywhere"
    QCheck.(make ~print:Qcalc.canonical_string gen_bool_expr)
    (fun e ->
      match Qcalc.classify e with
      | Qcalc.Const_true ->
          List.for_all (fun env -> eval_concrete env e) (assignments generated_vars)
      | _ -> true)

let prop_sound_false =
  QCheck.Test.make ~count:300 ~name:"qcalc i_sound_false: const-false is false everywhere"
    QCheck.(make ~print:Qcalc.canonical_string gen_bool_expr)
    (fun e ->
      match Qcalc.classify e with
      | Qcalc.Const_false ->
          List.for_all (fun env -> not (eval_concrete env e)) (assignments generated_vars)
      | _ -> true)

let prop_refuse =
  QCheck.Test.make ~count:100 ~name:"qcalc i_refuse_unknown: a spine is never a pass"
    QCheck.(make ~print:Qcalc.canonical_string gen_bool_expr)
    (fun e ->
      match Qcalc.classify (app Ir.And [ e; unknown "spine" ]) with
      | Qcalc.Refused _ -> true
      | _ -> false)

let prop_eq_identity =
  QCheck.Test.make ~count:200 ~name:"qcalc i_eq_identity: eq(P,P) is const-true"
    QCheck.(make ~print:Qcalc.canonical_string gen_bool_expr)
    (fun e -> Qcalc.classify (app Ir.Eq [ e; e ]) = Qcalc.Const_true)

let prop_eq_distinct =
  QCheck.Test.make ~count:200 ~name:"qcalc i_eq_identity: eq(P,Q) distinct varies"
    QCheck.(pair QCheck.(make ~print:Qcalc.canonical_string gen_bool_expr) QCheck.(make ~print:Qcalc.canonical_string gen_bool_expr))
    (fun (a, b) ->
      if Qcalc.canonical_string a = Qcalc.canonical_string b then true
      else match Qcalc.classify (app Ir.Eq [ a; b ]) with Qcalc.Varies -> true | _ -> false)

(* ---------- rundisc ---------- *)

let test_rundisc_table () =
  let facts = Run_disc.all_facts () in
  Alcotest.(check int) "288 fact combinations (the full domain)" 288
    (List.length facts);
  List.iter
    (fun f ->
      let outcomes =
        [ Run_disc.Passed; Run_disc.Failed; Run_disc.Did_not_run ]
        |> List.filter (fun o -> o = Run_disc.classify f)
      in
      Alcotest.(check int) "exactly one classification" 1 (List.length outcomes);
      (match Run_disc.classify f with
      | Run_disc.Passed -> (
          (* i_passed_requires_proof: an observation outcome at rc 0 with no
             failure summary, or rc 0 AND the run's own success summary; a
             killed run and the masked-crash shape are never a pass. *)
          let completed =
            (not f.Run_disc.empty_output)
            && not f.Run_disc.timed_out
            && f.Run_disc.rc <> Run_disc.No_rc
          in
          let proved =
            f.Run_disc.rc = Run_disc.Zero
            && (f.Run_disc.success_summary
               || (f.Run_disc.observation <> Run_disc.Obs_none
                  && not f.Run_disc.failure_summary))
          in
          Alcotest.(check bool) "passed needs a completed, proved run" true
            (completed && proved))
      | Run_disc.Failed -> (
          (* i_failed_requires_proof: rc nonzero AND failure evidence - the
             failure summary, an observation outcome or an auto-checked
             invariant failure. *)
          Alcotest.(check bool) "failed needs rc nonzero" true
            (f.Run_disc.rc = Run_disc.Nonzero);
          Alcotest.(check bool) "failed needs failure evidence" true
            (f.Run_disc.failure_summary
            || f.Run_disc.observation <> Run_disc.Obs_none
            || f.Run_disc.auto_inv_fail))
      | Run_disc.Did_not_run -> ());
      if f.Run_disc.rc = Run_disc.Zero && f.Run_disc.empty_output then
        Alcotest.(check bool) "masked crash never passes" false
          (Run_disc.classify f = Run_disc.Passed);
      if f.Run_disc.timed_out then
        Alcotest.(check bool) "timeout is did-not-run" true
          (Run_disc.classify f = Run_disc.Did_not_run);
      Alcotest.(check bool) "verdict iff failed" true
        (Run_disc.verdict f = (Run_disc.classify f = Run_disc.Failed)))
    facts

let mk_facts rc timed_out success failure empty =
  Run_disc.
    {
      rc;
      timed_out;
      success_summary = success;
      failure_summary = failure;
      empty_output = empty;
      observation = Obs_none;
      auto_inv_fail = false;
    }

let mk_facts_034 rc timed_out success failure empty observation auto_inv_fail =
  Run_disc.
    {
      rc;
      timed_out;
      success_summary = success;
      failure_summary = failure;
      empty_output = empty;
      observation;
      auto_inv_fail;
    }

(* rundisc i_observation_rc_keyed / i_observation_verdict_rc_keyed /
   i_warning_no_violation_passes / i_autoinv_never_init_false: the 0.34
   observation and auto-check shapes, mirrored over the named shapes and
   the rc-keyed arms of the fact domain. *)
let test_observation_shapes () =
  let reached =
    mk_facts_034 Run_disc.Zero false false false false Run_disc.Observed false
  in
  let warning =
    mk_facts_034 Run_disc.Zero false false false false Run_disc.Not_reached
      false
  in
  let unreached =
    mk_facts_034 Run_disc.Nonzero false false false false Run_disc.Not_reached
      false
  in
  let killed =
    mk_facts_034 Run_disc.No_rc false false false false Run_disc.Observed false
  in
  let autoinv =
    mk_facts_034 Run_disc.Nonzero false false false false Run_disc.Obs_none true
  in
  Alcotest.(check string) "a reached observation passes" "passed"
    (Run_disc.string_of_outcome (Run_disc.classify reached));
  Alcotest.(check string) "the auto-checked warning line passes" "passed"
    (Run_disc.string_of_outcome (Run_disc.classify warning));
  Alcotest.(check string)
    "the unreached driven observation is the QL004 red (failed, never a run error)"
    "failed"
    (Run_disc.string_of_outcome (Run_disc.classify unreached));
  Alcotest.(check bool) "the red carries a verdict" true
    (Run_disc.verdict unreached);
  Alcotest.(check string) "a killed run carrying an observation line never passes"
    "did-not-run"
    (Run_disc.string_of_outcome (Run_disc.classify killed));
  Alcotest.(check string) "an auto-checked invariant failure is a real red"
    "failed"
    (Run_disc.string_of_outcome (Run_disc.classify autoinv));
  Alcotest.(check bool) "the auto-check fact is never the init-returns-false shape"
    false (Run_disc.init_returns_false autoinv);
  (* the rc-keyed arms over the full domain: on a completed, summary-free
     observation run, rc 0 passes, rc nonzero is the red carrying the
     verdict, rc none is did-not-run; the verdict rides the outcome exactly
     when rc is nonzero. *)
  List.iter
    (fun f ->
      if
        f.Run_disc.observation <> Run_disc.Obs_none
        && not f.Run_disc.failure_summary
        && not f.Run_disc.timed_out
        && not f.Run_disc.empty_output
      then (
        (match f.Run_disc.rc with
        | Run_disc.Zero ->
            Alcotest.(check string) "rc zero observation passes" "passed"
              (Run_disc.string_of_outcome (Run_disc.classify f))
        | Run_disc.Nonzero ->
            Alcotest.(check string) "rc nonzero observation is the red" "failed"
              (Run_disc.string_of_outcome (Run_disc.classify f))
        | Run_disc.No_rc ->
            Alcotest.(check string) "rc none observation never completed"
              "did-not-run"
              (Run_disc.string_of_outcome (Run_disc.classify f)));
        if f.Run_disc.rc <> Run_disc.No_rc then
          Alcotest.(check bool) "the verdict is keyed on rc nonzero" true
            (Run_disc.verdict f = (f.Run_disc.rc = Run_disc.Nonzero))))
    (Run_disc.all_facts ())

let prop_rundisc =
  QCheck.Test.make ~count:500 ~name:"rundisc i_passed_requires_proof / i_failed_requires_proof / i_no_verdict / i_timeout: three-state invariants over the fact domain"
    QCheck.(map (fun i -> List.nth (Run_disc.all_facts ()) i) (int_range 0 287))
    (fun f ->
      let outcome = Run_disc.classify f in
      let passed_ok =
        outcome <> Run_disc.Passed
        || (f.Run_disc.rc = Run_disc.Zero && not f.Run_disc.empty_output
           && not f.Run_disc.timed_out
           && (f.Run_disc.success_summary
              || (f.Run_disc.observation <> Run_disc.Obs_none
                 && not f.Run_disc.failure_summary)))
      in
      let failed_ok =
        outcome <> Run_disc.Failed
        || (f.Run_disc.rc = Run_disc.Nonzero && not f.Run_disc.empty_output
           && (f.Run_disc.failure_summary
              || f.Run_disc.observation <> Run_disc.Obs_none
              || f.Run_disc.auto_inv_fail))
      in
      let timeout_ok = (not f.Run_disc.timed_out) || outcome = Run_disc.Did_not_run in
      let verdict_ok = Run_disc.verdict f = (outcome = Run_disc.Failed) in
      passed_ok && failed_ok && timeout_ok && verdict_ok)

let test_init_verdict_cases () =
  let pass = mk_facts Run_disc.Zero false true false false in
  let fail = mk_facts Run_disc.Nonzero false false true false in
  let string_of = Run_disc.string_of_evidence in
  Alcotest.(check string) "rust pass is evidence" "passed"
    (string_of (Run_disc.init_verdict "rust" pass));
  Alcotest.(check string) "typescript pass is not evidence" "not-evidence"
    (string_of (Run_disc.init_verdict "typescript" pass));
  Alcotest.(check string) "rust error is failed" "failed"
    (string_of (Run_disc.init_verdict "rust" fail));
  Alcotest.(check string) "typescript error is failed" "failed"
    (string_of (Run_disc.init_verdict "typescript" fail));
  Alcotest.(check string) "unpinned is not evidence" "not-evidence"
    (string_of (Run_disc.init_verdict "" pass))

let prop_init_evidence =
  QCheck.Test.make ~count:500
    ~name:"rundisc i_init_pass_requires_rust / i_ts_pass_not_evidence / i_init_error_both / i_unpinned_not_evidence: backend x facts"
    QCheck.(pair (int_range 0 2) (int_range 0 287))
    (fun (b, i) ->
      let backend = List.nth [ "rust"; "typescript"; "" ] b in
      let f = List.nth (Run_disc.all_facts ()) i in
      let verdict = Run_disc.init_verdict backend f in
      let classified = Run_disc.classify f in
      let pass_requires_rust =
        match verdict with
        | Run_disc.Evidence Run_disc.Passed -> backend = "rust"
        | _ -> true
      in
      let ts_pass_not_evidence =
        not
          (backend = "typescript" && classified = Run_disc.Passed
          && verdict = Run_disc.Evidence Run_disc.Passed)
      in
      let error_both =
        classified <> Run_disc.Failed
        || (backend <> "rust" && backend <> "typescript")
        || verdict = Run_disc.Evidence Run_disc.Failed
      in
      let unpinned = backend <> "" || verdict = Run_disc.Not_evidence in
      pass_requires_rust && ts_pass_not_evidence && error_both && unpinned)

(* ---------- runner parsers ---------- *)

let test_runner_witness_parse () =
  let text =
    "[ok] No violation found (25ms at 200 traces/second).\nWitnesses:\n\
     bound was witnessed in 5 trace(s) out of 5 explored (100.00%)\n\
     hasRole was witnessed in 0 trace(s) out of 5 explored (0.00%)"
  in
  Alcotest.(check (list (triple string int int)))
    "witness counts"
    [ ("bound", 5, 5); ("hasRole", 0, 5) ]
    (Runner.parse_witness_counts text)

(* The 0.34 `Observations:` block grammar, and the observation-outcome and
   auto-check line detection (rundisc's drive section and the 0.34
   shapes). *)
let test_runner_observation_parse () =
  let text =
    "[observed] Observed reachedTwo, which stopped the run (29ms).\n\
     Observations:\n\
     reachedTwo was observed in 10 trace(s) out of 10 explored (100.00%)\n\
     neverReached was observed in 0 trace(s) out of 10 explored (0.00%)"
  in
  Alcotest.(check (list (triple string int int)))
    "observation counts"
    [ ("reachedTwo", 10, 10); ("neverReached", 0, 10) ]
    (Runner.parse_observation_counts text);
  Alcotest.(check string) "reached outcome line" "observed"
    (match Runner.observation_of_text text with
     | Run_disc.Observed -> "observed"
     | other -> Run_disc.string_of_obs other);
  let not_reached =
    "[not observed] No trace reached neverReached (27ms at 370 traces/second).\n\
     Observations:\n\
     neverReached was observed in 0 trace(s) out of 10 explored (0.00%)\n\
     error: Observation not reached"
  in
  Alcotest.(check string) "the unreached driven observation" "not-reached"
    (Run_disc.string_of_obs (Runner.observation_of_text not_reached));
  let warning =
    "[warning] No violation found, but no trace reached sawTwo (35ms).\n\
     Use --seed=0x1 --backend=rust to reproduce."
  in
  Alcotest.(check string) "the auto-checked warning line" "not-reached"
    (Run_disc.string_of_obs (Runner.observation_of_text warning));
  Alcotest.(check string) "no observation line" "none"
    (Run_disc.string_of_obs
       (Runner.observation_of_text "[ok] No violation found"))

let test_runner_auto_invariant_names () =
  let text =
    "[violation] Found an issue (29ms at 138 traces/second).\n\
     \xe2\x9d\x8c bad\n\
     Use --verbosity=3 to show executions.\n\
     error: Invariant violated"
  in
  Alcotest.(check (list string)) "violated invariant names" [ "bad" ]
    (Runner.violated_invariant_names text);
  Alcotest.(check (list string)) "no violation block, no names" []
    (Runner.violated_invariant_names "[ok] No violation found")

(* rundisc i_drive_keyed_on_version / i_ql004_red_is_a_finding: the
   at-least version keying over the spec's VersionUniverse rows, and the
   unparsed-string exit rule. *)
let test_drive_keyed_on_version () =
  let witness = "witness" and observation = "observation" in
  let drive_of version =
    if Run_checks.version_at_least ~major:0 ~minor:34 version then
      observation
    else witness
  in
  List.iter
    (fun (version, expected) ->
      Alcotest.(check string)
        (Printf.sprintf "the drive for quint %s" version)
        expected (drive_of version))
    [
      ("0.33.1", witness);
      ("0.34.0", observation);
      ("0.34.1", observation);
      ("0.35.0", observation);
      ("1.0.0", observation);
      ("", witness);
      ("unknown", witness);
      ("not-a-version", witness);
    ]

(* The QNT501 non-enumerable refusal predicate: only a QNT501 whose message
   names the non-enumerable set qualifies; another QNT501 class and another
   QNT code do not. *)
let test_runner_non_enumerable_refusal () =
  Alcotest.(check (option string))
    "the QNT501 non-enumerable line is the refusal"
    (Some "Error [QNT501]: Infinite set Nat is non-enumerable")
    (Runner.non_enumerable_refusal
       " Error [QNT501]: Infinite set Nat is non-enumerable\n\n error: Runtime error");
  let absent label text =
    Alcotest.(check (option string)) label None
      (Runner.non_enumerable_refusal text)
  in
  absent "another QNT501 class is not the refusal"
    "Error [QNT501]: Name 'init' is not an action";
  absent "a different QNT code is not the refusal"
    "Error [QNT503]: Division by zero";
  absent "no error line is not the refusal" "[ok] No violation found"

(* The refusal location parser: the QNT501 non-enumerable shape yields its
   file, line and column. The init-layer and drive-layer ties read this
   location; the excerpt text is never consulted. A different code, a
   non-enumerable message, a malformed location line, a missing excerpt line
   or a missing error line fails closed. *)
let test_runner_refusal_location () =
  let shape ?(code = "QNT501")
      ?(message = "Infinite set Nat is non-enumerable")
      ?(at = "  at /tmp/spec.qnt:7:33")
      ?(excerpt =
          "  7:   observation unbounded = and { Nat.forall(n => x + n >= x) }")
      () =
    Printf.sprintf
      "\n Error [%s]: %s\n\n%s\n%s\n   ^^^^^^^^^^^^^^^^^^^^^^^^^^^\n\nerror: Runtime error\n"
      code message at excerpt
  in
  Alcotest.(check (option (triple string string string)))
    "the refusal location is parsed" (Some ("/tmp/spec.qnt", "7", "33"))
    (Runner.refusal_location (shape ()));
  let absent label text =
    Alcotest.(check (option (triple string string string))) label None
      (Runner.refusal_location text)
  in
  absent "a different QNT code is not the refusal" (shape ~code:"QNT503" ());
  absent "a QNT501 that is not non-enumerable is not the refusal"
    (shape ~message:"Name 'init' is not an action" ());
  absent "a malformed location line fails closed"
    (shape ~at:"  at not-a-location" ());
  absent "a location with no following line fails closed"
    "\n Error [QNT501]: Infinite set Nat is non-enumerable\n\n  at /tmp/spec.qnt:7:33";
  absent "no error line is not the refusal" "[ok] No violation found"

let test_runner_state_parse () =
  let text =
    "An example execution:\n\n[State 0] { mbt::actionTaken: \"init\", x: 0 }\n\n\
     [State 1]\n{\n  mbt::actionTaken: \"advance\",\n  x: 1\n}\n\n\
     [violation] Found an issue\n"
  in
  let states = Runner.parse_states text in
  Alcotest.(check int) "two states" 2 (List.length states);
  let last = List.nth states 1 in
  Alcotest.(check int) "last index" 1 (fst last);
  Alcotest.(check (option string)) "action attributed" (Some "advance")
    (Runner.action_of_state (snd last));
  check_has_substring "multi-line state body" "x: 1" (snd last)

(* A Sys_error reason names the evidence by role, not by
   the per-run temp path. Two unreadable files with identical content must
   produce byte-equal reasons; the errno text survives. *)
let test_runner_sys_error_path_independent () =
  let make name =
  let path = Filename.temp_file name ".itf.json" in
  let oc = open_out path in
  output_string oc {|{"states": [{}]}|};
  close_out oc;
  Unix.chmod path 0o000;
  path
  in
  let a = make "quint-audit-itf-a" and b = make "quint-audit-itf-b" in
  Fun.protect
  ~finally:(fun () ->
    List.iter
      (fun p ->
        (try Unix.chmod p 0o600 with _ -> ());
        try Sys.remove p with _ -> ())
      [ a; b ])
  (fun () ->
    let readable p =
      try
        let ic = open_in_bin p in
        close_in ic;
        true
      with Sys_error _ -> false
    in
    if readable a || readable b then Alcotest.skip ()
    else
      let reason p =
        match Runner.itf_trace p with
        | Error reason -> reason
        | Ok _ -> failf "unreadable file decoded unexpectedly"
      in
      let first = reason a and second = reason b in
      Alcotest.(check string) "Sys_error reason is byte-equal unmasked" first
        second;
      check_has_substring "reason keeps the errno text" "Permission denied"
        first)

(* ---------- checks ---------- *)

let check_clean check fixture =
  let findings = findings_for check (decode_fixture fixture) in
  Alcotest.(check int) (fixture ^ " passes " ^ Finding.string_of_check check) 0
    (List.length findings)

(* one defined filter behaviour for every clean QP002 cell - no fail
   and no warn. An info row is a designed disclosure (an unmodelled-spine
   note), never a regression; a demoted QP002 finding still fails here. *)
let qp002_no_fail_or_warn fixture =
  let findings = findings_for Finding.QP002 (decode_fixture fixture) in
  Alcotest.(check int) (fixture ^ ": no QP002 fail") 0
    (count_severity Finding.Fail findings);
  Alcotest.(check int) (fixture ^ ": no QP002 warn") 0
    (count_severity Finding.Warn findings)

let test_ql001 () =
  let findings = findings_for Finding.QL001 (decode_fixture "ql001_thin") in
  Alcotest.(check bool) "has inline logic" true
    (List.exists (fun f -> has_substring f.Finding.message "inline business logic") findings);
  Alcotest.(check bool) "has no-op fallback" true
    (List.exists (fun f -> has_substring f.Finding.message "no-op fallback") findings);
  Alcotest.(check bool) "has state-reading call" true
    (List.exists (fun f -> has_substring f.Finding.message "state-reading def") findings);
  Alcotest.(check int) "three QL001 findings" 3 (List.length findings);
  check_clean Finding.QL001 "ql001_clean"

let test_ql002 () =
  let findings = findings_for Finding.QL002 (decode_fixture "ql002_strings") in
  Alcotest.(check int) "three raw strings" 3 (List.length findings);
  Alcotest.(check bool) "names the literal" true
    (List.exists (fun f -> has_substring f.Finding.message "\"leader\"") findings);
  check_clean Finding.QL002 "ql002_clean"

let test_ql002_field () =
  let findings = findings_for Finding.QL002 (decode_fixture "ql002_field") in
  Alcotest.(check int) "one real string" 1 (List.length findings);
  check_has_substring "names the real literal" "\"leader\"" (List.hd findings).Finding.message;
  check_clean Finding.QL002 "ql002_field_clean"

let test_ql003 () =
  let findings = findings_for Finding.QL003 (decode_fixture "ql003_grouping") in
  Alcotest.(check int) "one candidate group" 1 (List.length findings);
  let message = (List.hd findings).Finding.message in
  check_has_substring "lists a" "a" message;
  check_has_substring "lists b" "b" message;
  Alcotest.(check bool) "warn only" true
    ((List.hd findings).Finding.severity = Finding.Warn);
  (match (List.hd findings).Finding.suggestion with
  | Some s -> check_has_substring "composition blind spot" "helper action" s
  | None -> failf "grouping has no suggestion");
  check_clean Finding.QL003 "ql003_clean"

let test_ql006 () =
  let findings = findings_for Finding.QL006 (decode_fixture "ql006_invariants") in
  Alcotest.(check int) "one fail" 1 (count_severity Finding.Fail findings);
  Alcotest.(check int) "one warn" 1 (count_severity Finding.Warn findings);
  Alcotest.(check bool) "literal fails" true
    (List.exists
       (fun f -> f.Finding.severity = Finding.Fail && has_substring f.Finding.message "no state variable")
       findings);
  Alcotest.(check bool) "premise warns" true
    (List.exists
       (fun f -> f.Finding.severity = Finding.Warn && has_substring f.Finding.message "constants")
       findings);
  check_clean Finding.QL006 "ql006_clean"

let test_ql006_chain () =
  let findings = findings_for Finding.QL006 (decode_fixture "ql006_chain") in
  Alcotest.(check int) "val chain has no findings" 0 (List.length findings);
  check_clean Finding.QL006 "ql006_chain_clean"

(* A val whose state path runs through an opaque non-pure def
   must warn as an unanalysed dependency, never claim const-only. This
   fixture's original subjects are non-propositions, so they are silent;
   the lattice claim is carried by the bool-typed comparison control below. *)
let test_ql006_opaque_def () =
  let findings = findings_for Finding.QL006 (decode_fixture "ql006_opaque_def") in
  Alcotest.(check int) "non-proposition subjects are silent" 0
    (List.length findings)

(* The negative control. A bool-typed proposition whose
   state path runs through an opaque non-pure def still warns as an unanalysed
   dependency, never claims const-only. *)
let test_ql006_opaque_def_control () =
  let findings =
    findings_for Finding.QL006 (decode_fixture "ql006_opaque_control")
  in
  Alcotest.(check int) "one finding" 1 (List.length findings);
  Alcotest.(check int) "it is a warn" 1 (count_severity Finding.Warn findings);
  Alcotest.(check int) "no const-only claim" 0
    (List.length
       (List.filter
          (fun f -> has_substring f.Finding.message "only constants")
          findings));
  List.iter
    (fun f ->
      check_has_substring "unanalysed dependency" "unanalysed" f.Finding.message;
      check_has_substring "names the opaque def" "stateDef" f.Finding.message)
    findings

(* QL006 traverses pure vals; a val built on a state-reading pure
   val is not falsely failed as a tautology. The pure val is
   itself a reporting subject, so its literal-comparison body is the one warn;
   the dependent val still has no finding. *)
let test_ql006_pure_chain () =
  let findings = findings_for Finding.QL006 (decode_fixture "ql006_pure_chain") in
  Alcotest.(check int) "one literal-bound warn" 1 (List.length findings);
  Alcotest.(check int) "the warn is a warn" 1
    (count_severity Finding.Warn findings);
  check_has_substring "literal bound named" "literal bound"
    (List.hd findings).Finding.message

(* Pure val and nullary pure def declarations are QL006/QP001 reporting
   subjects. A parameterised pure def is a function, not a property, and stays
   a dependency node only (the fixture carries `inc(v)` as the control). *)
let test_ql006_pure_tautology () =
  let findings =
    findings_for Finding.QL006 (decode_fixture "ql006_pure_tautology")
  in
  Alcotest.(check int) "two pure tautology fails" 2
    (count_severity Finding.Fail findings);
  Alcotest.(check int) "no non-fail findings" 2 (List.length findings);
  List.iter
    (fun f ->
      check_has_substring "tautology class" "tautology over state"
        f.Finding.message)
    findings

(* A declaration that is not a proposition is not a QL006
   subject, whatever its qualifier: an untyped literal set, a set constant,
   a typed string constant. *)
let test_ql006_subject_constants () =
  let findings =
    findings_for Finding.QL006 (decode_fixture "ql006_subject_constants")
  in
  Alcotest.(check int) "no QL006 finding for a non-proposition" 0
    (List.length findings)

(* The subject set still admits genuine boolean
   tautologies - a declared bool, an Eq proposition, a Not proposition. *)
let test_ql006_subject_propositions () =
  let findings =
    findings_for Finding.QL006 (decode_fixture "ql006_subject_propositions")
  in
  Alcotest.(check int) "three tautology fails" 3
    (count_severity Finding.Fail findings);
  Alcotest.(check int) "no other findings" 3 (List.length findings);
  List.iter
    (fun f ->
      check_has_substring "tautology class" "tautology over state"
        f.Finding.message)
    findings

(* Two real corpus shapes: an int constant that the subject-set rule
   leaves silent, and an `and` proposition that stays a legitimate
   tautology fail. *)
let test_ql006_corpus_shapes () =
  let findings =
    findings_for Finding.QL006 (decode_fixture "ql006_corpus_shapes")
  in
  Alcotest.(check int) "only the proposition is reported" 1
    (List.length findings);
  Alcotest.(check int) "the proposition is a fail" 1
    (count_severity Finding.Fail findings);
  check_has_substring "tautology class" "tautology over state"
    (List.hd findings).Finding.message

(* A bool-typed declaration whose body is a call is in the
   subject set by its type but QL006 cannot analyse it. The check must name the
   refusal as an Info rather than leave the declaration silent. *)
let test_ql006_call_refusal () =
  let findings =
    findings_for Finding.QL006 (decode_fixture "ql006_call_refusal")
  in
  Alcotest.(check int) "one refusal" 1 (List.length findings);
  Alcotest.(check int) "the refusal is an info" 1
    (count_severity Finding.Info findings);
  check_has_substring "refusal text"
    "invariant body is a call; QL006 did not evaluate it"
    (List.hd findings).Finding.message

(* A declaration whose own parameter shares a module var's
   name. Unseeded, the parameter is counted as a module reference and the body
   reads as a literal bound; seeded, the declaration references no state and is
   a tautology. The cell pins the seeded result. *)
let test_ql006_param_seed () =
  let findings = findings_for Finding.QL006 (decode_fixture "ql006_param_seed") in
  Alcotest.(check int) "one finding" 1 (List.length findings);
  Alcotest.(check int) "the parameter is not a module reference" 1
    (count_severity Finding.Fail findings);
  check_has_substring "tautology class" "tautology over state"
    (List.hd findings).Finding.message

let test_qp001_pure_tautology () =
  let findings =
    findings_for Finding.QP001 (decode_fixture "ql006_pure_tautology")
  in
  Alcotest.(check int) "two constant-true fails" 2
    (count_severity Finding.Fail findings);
  List.iter
    (fun f ->
      check_has_substring "constant true named" "constant true"
        f.Finding.message)
    findings

(* The nullary guard is scoped to the shape it was written
   for. A parameterised plain val, a parameterised Temporal and a pure def
   whose parameter is unused are reporting subjects. *)
let test_ql006_parameterised_subjects () =
  let findings =
    findings_for Finding.QL006 (decode_fixture "ql006_param_subjects")
  in
  Alcotest.(check int) "parameterised val is reported" 1
    (count_severity Finding.Fail findings);
  Alcotest.(check int) "nothing else is reported" 1 (List.length findings);
  check_has_substring "tautology class" "tautology over state"
    (List.hd findings).Finding.message

let test_qp001_parameterised_subjects () =
  let findings =
    findings_for Finding.QP001 (decode_fixture "ql006_param_subjects")
  in
  Alcotest.(check int) "parameterised val and temporal are reported" 2
    (count_severity Finding.Fail findings);
  List.iter
    (fun f ->
      check_has_substring "constant false named" "constant false"
        f.Finding.message)
    findings

(* The bound itself: a parameterised pure def whose parameter is referenced in
   the body is a function, not a property. The parameter reads as a free name,
   which the tautology classifier would count as no state reference and report
   as "references no state variable" - a false tautology. That shape stays
   excluded; an unused parameter does not change the classification, so it is
   reported. *)
let test_ql006_pure_parameter_bound () =
  let findings =
    findings_for Finding.QL006 (decode_fixture "ql006_pure_param_bound")
  in
  Alcotest.(check int) "only the unused-parameter pure def is reported" 1
    (List.length findings);
  check_has_substring "tautology class" "tautology over state"
    (List.hd findings).Finding.message

let test_qp001_pure_parameter_bound () =
  let findings =
    findings_for Finding.QP001 (decode_fixture "ql006_pure_param_bound")
  in
  Alcotest.(check int) "only the unused-parameter pure def is reported" 1
    (List.length findings);
  check_has_substring "constant true named" "constant true"
    (List.hd findings).Finding.message

(* QL006 keeps firing on a parameterised `invariant`/`observation`, per the
   reading recorded in spec/README.md's disposition map. All three
   declarations read a parameter, so they are coverage-row declarations for
   QP001 - which never makes them QP001 subjects - and QL006's own question
   is asked of all three. The coverage rows stay. *)
let test_ql006_parameterised_invariant_subjects () =
  let program = decode_fixture "ql006_param_inv" in
  let findings = findings_for Finding.QL006 program in
  Alcotest.(check int) "one warn per subject, parameterised included" 3
    (List.length findings);
  Alcotest.(check int) "all three are warnings" 3
    (count_severity Finding.Warn findings);
  Alcotest.(check int) "no QP001 subject on the gated shapes" 0
    (List.length (findings_for Finding.QP001 program));
  let gated_rows =
    List.filter
      (fun (f : Finding.finding) ->
        has_substring f.Finding.message "reads a parameter")
      (findings_for Finding.QP005 program)
  in
  Alcotest.(check int) "the coverage rows still disclose both gated shapes" 2
    (List.length gated_rows)

(* QP002 keeps its own finding on a state-reading pure declaration; the
   QL006 subjects in this fixture are constants, so the QL006 half is
   the silence on `2 + 1`; the bool tautology control below carries the
   teeth. *)
let test_pure_state_reading_single_report () =
  let program = decode_fixture "qp002_pureval" in
  let qp002 = findings_for Finding.QP002 program in
  Alcotest.(check int) "QP002 reports the state-reading pure val once" 1
    (List.length qp002);
  check_has_substring "QP002 names the declaration" "`bad`"
    (List.hd qp002).Finding.message;
  let ql006 = findings_for Finding.QL006 program in
  Alcotest.(check int) "QL006 is silent on the constant pure val" 0
    (List.length ql006)

(* The negative control. A bool-typed genuine tautology
   still produces a QL006 fail. *)
let test_pure_state_reading_bool_control () =
  let findings =
    findings_for Finding.QL006 (decode_fixture "ql006_bool_tautology")
  in
  Alcotest.(check int) "one finding" 1 (List.length findings);
  Alcotest.(check int) "it is a fail" 1 (count_severity Finding.Fail findings);
  check_has_substring "tautology class" "tautology over state"
    (List.hd findings).Finding.message

let test_ql008 () =
  let findings = findings_for Finding.QL008 (decode_fixture "ql008_vars") in
  Alcotest.(check int) "one gap" 1 (List.length findings);
  let f = List.hd findings in
  check_has_substring "names y" "`y`" f.Finding.message;
  (* The walk follows helper-action calls, so the direct-only caveat
     is removed from the headline, and the composition note is gone from
     the suggestion, which is now the stutter only. *)
  Alcotest.(check bool) "direct-only caveat removed" false
    (has_substring f.Finding.message "direct assignments only");
  (match f.Finding.suggestion with
  | Some s -> Alcotest.(check string) "stutter suggestion" "y' = y." s
  | None -> failf "gap has no suggestion");
  check_clean Finding.QL008 "ql008_clean"

(* Assignment coverage follows calls to module actions, recursively. The
   cycle fixture's IR is mutated directly: quint parse refuses cyclic
   declarations with QNT099, so a cycle can only be exercised at the IR
   layer. *)
let test_ql008_helper_all () = check_clean Finding.QL008 "ql008_helper_all"

let test_ql008_helper_partial () =
  let findings =
    findings_for Finding.QL008 (decode_fixture "ql008_helper_partial")
  in
  Alcotest.(check int) "the helper's own stutter plus the wrapper's gap" 2
    (List.length findings);
  List.iter
    (fun f ->
      check_has_substring "names the unassigned var" "`b`" f.Finding.message;
      Alcotest.(check bool) "does not name the assigned var" false
        (has_substring f.Finding.message "`a`"))
    findings;
  Alcotest.(check int) "the wrapper is credited for `a`" 1
    (List.length
       (List.filter
          (fun f -> has_substring f.Finding.message "action wrapper")
          findings))

let test_ql008_helper_chain () = check_clean Finding.QL008 "ql008_helper_chain"

let test_ql008_helper_cycle () =
  let findings =
    findings_for Finding.QL008 (decode_fixture "ql008_helper_cycle")
  in
  Alcotest.(check int) "one cycle finding" 1 (List.length findings);
  let f = List.hd findings in
  Alcotest.(check bool) "info severity" true (f.Finding.severity = Finding.Info);
  check_has_substring "names ping" "`ping`" f.Finding.message;
  check_has_substring "names pong" "`pong`" f.Finding.message;
  Alcotest.(check int) "no census is claimed through the cycle" 0
    (count_severity Finding.Warn findings)

let test_ql008_stutter () =
  let findings = findings_for Finding.QL008 (decode_fixture "ql008_stutter") in
  Alcotest.(check int) "one stutter warning" 1 (List.length findings);
  let f = List.hd findings in
  Alcotest.(check bool) "warn severity" true
    (f.Finding.severity = Finding.Warn);
  check_has_substring "names b" "`b`" f.Finding.message;
  (match f.Finding.suggestion with
  | Some s ->
      Alcotest.(check string) "suggestion unchanged"
        "b' = b."
        s
  | None -> failf "stutter has no suggestion")

let test_ql008_pure_def () =
  let findings = findings_for Finding.QL008 (decode_fixture "ql008_pure_def") in
  Alcotest.(check int) "a pure def contributes no credit" 2
    (List.length findings);
  List.iter
    (fun f ->
      Alcotest.(check bool) "warn severity" true
        (f.Finding.severity = Finding.Warn);
      check_has_substring "the called pure def is not credited" "action wrapper"
        f.Finding.message)
    findings;
  Alcotest.(check bool) "names a" true
    (List.exists (fun f -> has_substring f.Finding.message "`a`") findings);
  Alcotest.(check bool) "names b" true
    (List.exists (fun f -> has_substring f.Finding.message "`b`") findings)

let test_ql009 () =
  let incomplete = findings_for Finding.QL009 (decode_fixture "ql009_step") in
  Alcotest.(check int) "one missing action" 1 (List.length incomplete);
  check_has_substring "names b" "b" (List.hd incomplete).Finding.message;
  Alcotest.(check bool) "headline drops the direct-only caveat" false
    (has_substring (List.hd incomplete).Finding.message "not visible");
  (match (List.hd incomplete).Finding.suggestion with
  | Some s ->
      Alcotest.(check string) "suggestion is the bare instruction"
        "add b to the step branches." s
  | None -> failf "omission has no suggestion");
  let missing = findings_for Finding.QL009 (decode_fixture "ql009_missing") in
  Alcotest.(check int) "missing step" 1 (List.length missing);
  check_has_substring "says no step" "no `step`" (List.hd missing).Finding.message;
  check_clean Finding.QL009 "ql009_clean"

(* Reachability and thinness follow calls to module actions. *)
let test_ql009_reach_helper () =
  check_clean Finding.QL009 "ql009_helper_reach"

let test_ql009_orphan () =
  let findings = findings_for Finding.QL009 (decode_fixture "ql009_orphan") in
  Alcotest.(check int) "one genuinely unreachable action" 1
    (List.length findings);
  check_has_substring "names the orphan" "action b is not visibly reachable"
    (List.hd findings).Finding.message

let test_ql009_cycle () = check_clean Finding.QL009 "ql009_cycle"

(* The step shape test is Let-aware. A `nondet` prefix decodes
   as a Let and the any composition sits under the binder: without the
   Let-aware walk, the shape warn would fire on a type-correct spec. *)
let test_ql009_let_step () =
  let findings = findings_for Finding.QL009 (decode_fixture "ql009_let_step") in
  Alcotest.(check int) "a let-wrapped any composition is complete" 0
    (List.length findings)

(* An unreadable body is an Info coverage gap, never a
   classification. The IR is doctored in the decoder mirror style: the body's
   kind becomes one the decoder preserves as Unknown, node id and span
   unchanged. *)
let unknown_body id = `Assoc [ ("kind", `String "futureSpine"); ("id", `Int id) ]

let doctor_decl_body name ir =
  replace_declaration name
    (fun d ->
      let id =
        match assoc_field "id" (assoc_field "expr" d) with
        | `Int i -> i
        | _ -> failf "doctored declaration body id is not an int"
      in
      replace_field "expr" (unknown_body id) d)
    ir

let test_ql001_unknown_body () =
  let raw = raw_fixture "ql001_thin_leaf" in
  let program =
    expect_decode "doctored QL001 body"
      (decode_raw { raw with ir = doctor_decl_body "advance" raw.ir })
  in
  let findings = findings_for Finding.QL001 program in
  Alcotest.(check int) "no thin warn over an unreadable body" 0
    (count_severity Finding.Warn findings);
  Alcotest.(check int) "one info coverage gap" 1 (List.length findings);
  let f = List.hd findings in
  Alcotest.(check bool) "info severity" true
    (f.Finding.severity = Finding.Info);
  check_has_substring "names the gap" "thinness coverage for `advance` skipped"
    f.Finding.message

let test_ql009_unknown_step () =
  let raw = raw_fixture "ql009_step" in
  let program =
    expect_decode "doctored step body"
      (decode_raw { raw with ir = doctor_decl_body "step" raw.ir })
  in
  let findings = findings_for Finding.QL009 program in
  Alcotest.(check int) "no hard classification over an unreadable step" 0
    (count_severity Finding.Warn findings);
  Alcotest.(check int) "one info coverage gap" 1 (List.length findings);
  let f = List.hd findings in
  Alcotest.(check bool) "info severity" true
    (f.Finding.severity = Finding.Info);
  check_has_substring "says coverage is incomplete" "coverage is incomplete"
    f.Finding.message

let thin_messages fixture =
  findings_for Finding.QL001 (decode_fixture fixture)
  |> List.filter (fun f -> has_substring f.Finding.message "not an all/any composition")

let test_ql001_wrapper () =
  Alcotest.(check int) "wrapper call is not thin" 0
    (List.length (thin_messages "ql001_wrapper"))

let test_ql001_thin_leaf () =
  Alcotest.(check int) "genuinely thin action still warns" 1
    (List.length (thin_messages "ql001_thin_leaf"))

let test_ql001_pure_call () =
  Alcotest.(check int) "pure def callee gets no credit" 1
    (List.length (thin_messages "ql001_pure_call"))

let test_qp001 () =
  let findings = findings_for Finding.QP001 (decode_fixture "qp001_literal_false") in
  Alcotest.(check int) "two fails" 2 (count_severity Finding.Fail findings);
  Alcotest.(check bool) "const-false named" true
    (List.exists (fun f -> has_substring f.Finding.message "constant false") findings);
  Alcotest.(check bool) "const-true named" true
    (List.exists (fun f -> has_substring f.Finding.message "constant true") findings);
  check_clean Finding.QP001 "qp001_clean"

let test_qp002 () =
  let findings = findings_for Finding.QP002 (decode_fixture "qp002_puredef") in
  Alcotest.(check int) "one fail" 1 (count_severity Finding.Fail findings);
  let fail = List.find (fun f -> f.Finding.severity = Finding.Fail) findings in
  Alcotest.(check bool) "fail severity" true (fail.Finding.severity = Finding.Fail);
  check_has_substring "names x" "`x`" fail.Finding.message;
  Alcotest.(check bool) "no QNT200 attribution" false
    (has_substring fail.Finding.message "QNT200");
  qp002_no_fail_or_warn "qp002_clean"

let test_qp002_pureval () =
  let findings = findings_for Finding.QP002 (decode_fixture "qp002_pureval") in
  Alcotest.(check int) "one fail" 1 (count_severity Finding.Fail findings);
  let f = List.find (fun f -> f.Finding.severity = Finding.Fail) findings in
  Alcotest.(check bool) "fail severity" true (f.Finding.severity = Finding.Fail);
  check_has_substring "names bad" "`bad`" f.Finding.message;
  check_has_substring "names x" "`x`" f.Finding.message;
  check_has_substring "no QNT200 attribution" "pure val" f.Finding.message;
  qp002_no_fail_or_warn "qp002_pureval_clean"

(* The declaration's own parameters are bound before the `vars`
   test: a parameter that shares a module var's name is not a state read,
   a shadowed var still is, and over-seeding and the `let` binder path
   stay unchanged. *)
  let test_qp002_param_shadow () = qp002_no_fail_or_warn "qp002_param_shadow"
 
let test_qp002_param_renamed () =
  qp002_no_fail_or_warn "qp002_param_renamed"

let test_qp002_genuine_read () =
  let findings =
    findings_for Finding.QP002 (decode_fixture "qp002_genuine_read")
  in
  Alcotest.(check int) "one fail" 1 (List.length findings);
  Alcotest.(check bool) "fail severity" true
    ((List.hd findings).Finding.severity = Finding.Fail);
  check_has_substring "names pl" "`pl`" (List.hd findings).Finding.message

let test_qp002_let_shadow () = qp002_no_fail_or_warn "qp002_let_shadow"

let test_clean_spec () =
  (* one defined filter behaviour for every clean assertion - no fail
     and no warn. An info row is a designed disclosure (a coverage row, an
     unmodelled-spine note), never a regression; a demoted finding still
     fails here. *)
  let findings = run_checks (decode_fixture "clean") in
  Alcotest.(check int) "clean fixture has no fail" 0
    (count_severity Finding.Fail findings);
  Alcotest.(check int) "clean fixture has no warn" 0
    (count_severity Finding.Warn findings);
  (* The fixture's disclosed declarations (two parameter-reading pure defs,
     four actions) carry coverage rows; a checked subject draws none. *)
  List.iter
    (fun (f : Finding.finding) ->
      if f.Finding.check = Finding.QP005 then begin
        Alcotest.(check bool) "a coverage row is info" true
          (f.Finding.severity = Finding.Info);
        Alcotest.(check bool) "a coverage row owns no class" true
          (f.Finding.owner = None)
      end)
    findings

(* ---------- the coverage rows (the irdecode mirrors) ---------- *)

let coverage_rows_for name = findings_for Finding.QP005 (decode_fixture name)

(* irdecode i_gated_parameterised_requires_coverage: a parameter-reading
   `pure def`, `invariant` and `observation` draw one info coverage row each
   with no owner, and no QP001 row (the nullary property check does not
   apply; QNT200 is an upstream fact, not the row's basis). *)
let test_coverage_rows_gated_parameterised () =
  let rows = coverage_rows_for "gated_param_probe" in
  let gated =
    List.filter
      (fun (f : Finding.finding) -> has_substring f.Finding.message "reads a parameter")
      rows
  in
  Alcotest.(check int) "one row per gated kind" 3 (List.length gated);
  List.iter
    (fun (f : Finding.finding) ->
      Alcotest.(check bool) "info severity" true (f.Finding.severity = Finding.Info);
      Alcotest.(check bool) "owner is null" true (f.Finding.owner = None);
      check_has_substring "the QNT200 boundary text" "upstream fact"
        f.Finding.message)
    gated;
  Alcotest.(check int) "no QP001 row on the gated declarations" 0
    (List.length (findings_for Finding.QP001 (decode_fixture "gated_param_probe")))

(* irdecode i_unowned_qualifier_requires_coverage: a `run`, a plain `def`
   and an action draw rows with no owner, in either arity. *)
let test_coverage_rows_unowned_qualifiers () =
  let rows = coverage_rows_for "gated_param_probe" in
  let unowned =
    List.filter
      (fun (f : Finding.finding) ->
        has_substring f.Finding.message "horizon-registry debt")
      rows
  in
  Alcotest.(check int) "the unowned classes draw rows" 5 (List.length unowned);
  List.iter
    (fun name ->
      Alcotest.(check bool) ("`" ^ name ^ "` draws an unowned row") true
        (List.exists
           (fun (f : Finding.finding) ->
             has_substring f.Finding.message ("`" ^ name ^ "`")
             && has_substring f.Finding.message "horizon-registry debt")
           unowned))
    [ "s_runnull"; "s_plainnull"; "s_actionnull"; "init"; "step" ];
  List.iter
    (fun (f : Finding.finding) ->
      Alcotest.(check bool) "owner is null" true (f.Finding.owner = None))
    unowned

(* irdecode i_property_qualifier_is_checked (the composed cell): the
   exemption is exercised only on a declaration the property check asks -
   the checked subjects draw no coverage row. *)
let test_coverage_rows_exempt_subjects () =
  let rows = coverage_rows_for "gated_param_probe" in
  Alcotest.(check int) "exactly the eight disclosed rows" 8 (List.length rows);
  List.iter
    (fun name ->
      Alcotest.(check bool) (name ^ " draws no coverage row") false
        (List.exists
           (fun (f : Finding.finding) ->
             has_substring f.Finding.message ("`" ^ name ^ "`"))
           rows))
    [
      "checkedVal"; "checkedPureDef"; "checkedInvariant"; "checkedObservation";
      "parameterisedVal"; "unusedParamPureDef"; "checkedTemporal";
    ]

(* qcalc i_new_kinds_are_subjects / i_no_non_property_subject: a nullary
   `invariant` and a nullary `observation` are QP001 subjects like a nullary
   `val`; a gated qualifier that reads a parameter is not. *)
let test_qp001_new_kinds_are_subjects () =
  let findings = findings_for Finding.QP001 (decode_fixture "qp001_new_kinds") in
  Alcotest.(check int) "the nullary new kinds are constant-false fails" 3
    (count_severity Finding.Fail findings);
  List.iter
    (fun (f : Finding.finding) ->
      check_has_substring "constant false named" "constant false" f.Finding.message)
    findings

(* The census (QL006's subject filter, the irdecode `censusCandidate`
   mirror): a `val`, `invariant` or `observation` qualifier, with a body. A
   parameterised `invariant`/`observation` stays a QL006 subject (the reading
   recorded in spec/README.md's disposition map); a parameterised
   `pure def` whose parameter is read does not. The QP001 subject set and the
   QP005 coverage rows keep the reads-a-parameter exclusion: that is a
   different check's question. *)
let test_ql006_new_kinds_census () =
  let program = decode_fixture "gated_param_probe" in
  let m =
    match program.Ir.modules with
    | m :: _ -> m
    | [] -> failf "gated_param_probe has no modules"
  in
  let symbols = Symbols.build ~resolution:program.Ir.resolution m in
  let ctx = Checks.{ program; module_ = m; symbols } in
  let names =
    List.sort compare
      (List.map (fun (d : Ir.declaration) -> d.Ir.name) (Checks.vals ctx))
  in
  Alcotest.(check (list string))
    "the census holds the val, invariant and observation subjects, at any arity"
    [
      "checkedInvariant"; "checkedObservation"; "checkedPureDef"; "checkedVal";
      "gatedInvariant"; "gatedObservation"; "parameterisedVal";
      "unusedParamPureDef";
    ]
    names

(* ---------- the coverage-horizon registry (the lint mirrors) ---------- *)

let horizons_fixture name =
  let path =
    match Sys.file_exists ("fixtures/horizons/" ^ name) with
    | true -> "fixtures/horizons/" ^ name
    | false -> "test/fixtures/horizons/" ^ name
  in
  read_file path

let live_registry_path =
  match Sys.file_exists "../docs/coverage-horizons.jdn" with
  | true -> "../docs/coverage-horizons.jdn"
  | false -> "docs/coverage-horizons.jdn"

let failures_of_fixture name =
  match Horizons.parse (horizons_fixture name) with
  | Error reason -> failf "%s: parse failed: %s" name reason
  | Ok rows -> Horizons.check rows

let mentions needle failures =
  List.exists (fun failure -> has_substring failure needle) failures

let test_horizons_live_registry () =
  let text = read_file live_registry_path in
  let rows =
    match Horizons.parse text with
    | Error reason -> failf "the live registry parses: %s" reason
    | Ok rows -> rows
  in
  let failures = Horizons.check rows in
  Alcotest.(check int) "the live registry carries the three debt rows" 3
    (List.length rows);
  Alcotest.(check int) "the debt clock fails on exactly the three rows" 3
    (List.length failures);
  List.iter
    (fun failure ->
      check_has_substring "a debt row fails on the debt clock"
        "owner is none and the horizon is not discharged" failure)
    failures;
  List.iter
    (fun klass ->
      Alcotest.(check bool) (klass ^ " is a live debt row") true
        (mentions (klass ^ ":") failures))
    [ "run"; "plain-def"; "action" ]

(* a row removed while its class is unowned fails. *)
let test_horizons_missing_row_fails () =
  let failures = failures_of_fixture "empty.jdn" in
  Alcotest.(check int) "every unowned class demands a row" 3
    (List.length failures);
  List.iter
    (fun klass ->
      Alcotest.(check bool) (klass ^ " absent fails") true
        (mentions (klass ^ ": the coverage row is absent") failures))
    [ "run"; "plain-def"; "action" ]

(* any owner-nil row fails the debt clock, tracked class or not. *)
let test_horizons_debt_clock () =
  let failures = failures_of_fixture "nil-unknown-class.jdn" in
  Alcotest.(check bool) "an owner-nil row for an unknown class fails" true
    (mentions "futureClass: owner is none and the horizon is not discharged"
       failures)

(* a discharge claim without an owner is incoherent. *)
let test_horizons_discharge_without_owner () =
  let failures = failures_of_fixture "nil-discharged.jdn" in
  Alcotest.(check bool) "a discharge claim without an owner fails" true
    (mentions "a discharge claim without an owner" failures)

(* two rows claiming one class fail. *)
let test_horizons_duplicate_class () =
  let failures = failures_of_fixture "duplicate.jdn" in
  Alcotest.(check bool) "a duplicate class fails" true
    (mentions "run: more than one row claims the class" failures)

(* an invented owner code fails. *)
let test_horizons_invented_owner () =
  let failures = failures_of_fixture "invented-owner.jdn" in
  Alcotest.(check bool) "an invented owner fails" true
    (mentions "owner \"QL012\" is not a registered check" failures)

(* a registered check that does not own the class for the property
   question fails. *)
let test_horizons_wrong_owner () =
  let failures = failures_of_fixture "wrong-owner.jdn" in
  Alcotest.(check bool) "a non-owning owner fails" true
    (mentions
       "QL001 is a registered check but does not own the class for the property question"
       failures)

(* a discharge carries the discharging check and date in the row
   itself. *)
let test_horizons_unevidenced_discharge () =
  let failures = failures_of_fixture "unevidenced.jdn" in
  Alcotest.(check bool) "an evidence-free discharge fails" true
    (mentions
       "the discharge claim carries no evidence: the discharging check is missing"
       failures)

(* an evidenced retired row fails nothing of its own. *)
let test_horizons_evidenced_row_passes () =
  let failures = failures_of_fixture "evidenced.jdn" in
  Alcotest.(check bool) "the evidenced retired row produces no failure" false
    (List.exists
       (fun failure -> has_substring failure "property:")
       failures);
  Alcotest.(check int) "only the three absent live rows fail" 3
    (List.length failures)

(* trailing junk after the closing brace, and a second row on one
   line, are rejected - never silently ignored, never silently dropped. *)
let test_horizons_parser_rejects () =
  List.iter
    (fun name ->
      match Horizons.parse (horizons_fixture name) with
      | Error _ -> ()
      | Ok _ -> failf "%s: a malformed registry must not parse" name)
    [ "trailing-junk.jdn"; "two-per-line.jdn" ]

(* a discharge check owns the row's class for the property question,
   like the owner. *)
let test_horizons_wrong_discharger () =
  let failures = failures_of_fixture "wrong-discharger.jdn" in
  Alcotest.(check bool) "a non-owning discharger fails" true
    (mentions
       "the discharging check QL001 does not own the class for the property question"
       failures)

(* `:discharged` is an exact token over unquoted text. A quoted value
   that mentions the field, and an escaped quote inside a value, both leave
   the row's real field authoritative; a missing field and a token prefix are
   malformed rows, never accepted ones. *)
let test_horizons_discharged_field_is_a_token () =
  List.iter
    (fun name ->
      let failures = failures_of_fixture name in
      Alcotest.(check bool) (name ^ ": the real false field stands") true
        (mentions "property: the horizon is not discharged" failures))
    [ "quoted-mention.jdn"; "escaped-quote.jdn" ];
  List.iter
    (fun name ->
      match Horizons.parse (horizons_fixture name) with
      | Error _ -> ()
      | Ok _ -> failf "%s: a malformed :discharged must not parse" name)
    [ "escaped-quote-missing-field.jdn"; "prefix-discharged.jdn" ];
  (match Horizons.parse (horizons_fixture "prefix-discharged.jdn") with
  | Error reason ->
      check_has_substring "the token error names the value"
        "neither true nor false" reason
  | Ok _ -> failf "prefix-discharged.jdn must not parse")

(* a discharge date is a calendar date. *)
let test_horizons_calendar_date () =
  let failures = failures_of_fixture "bad-date.jdn" in
  Alcotest.(check bool) "a shape-valid, calendar-invalid date fails" true
    (mentions "is not a calendar date" failures);
  Alcotest.(check bool) "a real date passes" true (Horizons.valid_date "2026-11-25");
  Alcotest.(check bool) "a leap day passes in a leap year" true
    (Horizons.valid_date "2024-02-29");
  Alcotest.(check bool) "a leap day fails outside a leap year" false
    (Horizons.valid_date "2026-02-29");
  Alcotest.(check bool) "month 13 fails" false (Horizons.valid_date "2026-13-01");
  Alcotest.(check bool) "a short shape fails" false (Horizons.valid_date "26-11-25")

(* ---------- the row grammar (the malformed-row shapes as a class) ---------- *)

(* Fields are recognised only at row-item positions. A field-shaped mention
   inside a quoted value is value text; an unescaped mention closes the value
   early and leaves a bare atom with no field, which is malformed. Duplicate
   fields, an empty :horizon, a bare field with no value and an unclosed value
   are all malformed rows: each fails the whole registry (exit 2), never a
   partial parse. *)
let test_horizons_row_grammar () =
  List.iter
    (fun name ->
      match Horizons.parse (horizons_fixture name) with
      | Error _ -> ()
      | Ok _ -> failf "%s: a malformed row must not parse" name)
    [ "grammar-duplicate-owner.jdn"; "grammar-duplicate-date.jdn";
      "grammar-empty-horizon.jdn"; "grammar-bare-discharged.jdn";
      "grammar-field-no-value.jdn"; "grammar-unclosed-value.jdn";
      "grammar-nested-quote-owner.jdn"; "grammar-nested-quote-evidence.jdn";
      "grammar-nested-quote-discharger.jdn" ];
  (* The escaped forms parse, and the row's real fields are the ones read. *)
  Alcotest.(check bool)
    "the decoy owner is value text; the lint fails the incoherent row" true
    (mentions "a discharge claim without an owner"
       (failures_of_fixture "grammar-escaped-owner.jdn"));
  Alcotest.(check bool)
    "the evidence mention is value text; the lint fails the row" true
    (mentions "the discharging check is missing"
       (failures_of_fixture "grammar-escaped-evidence.jdn"));
  Alcotest.(check bool) "the real discharger is read" true
    (mentions "the discharging check QL006 does not own the class"
       (failures_of_fixture "grammar-escaped-discharger.jdn"))

(* The positive case: one value carrying every field-shaped substring leaves
   every real field authoritative and exact. *)
let test_horizons_field_shaped_value_is_text () =
  match Horizons.parse (horizons_fixture "grammar-field-shaped-value.jdn") with
  | Error reason -> failf "the field-shaped value row parses: %s" reason
  | Ok [ row ] ->
      Alcotest.(check string) "the class" "property" row.Horizons.klass;
      Alcotest.(check (option string)) "the owner" (Some "QP001")
        row.Horizons.owner;
      Alcotest.(check string) "the horizon keeps its field-shaped text"
        "lists :class \"run\" :owner \"QP001\" :discharged true as examples"
        row.Horizons.horizon;
      Alcotest.(check bool) "the discharge flag" true row.Horizons.discharged;
      Alcotest.(check (option string)) "the discharging check" (Some "QP001")
        row.Horizons.discharge_check;
      Alcotest.(check (option string)) "the date" (Some "2026-01-01")
        row.Horizons.discharge_date
  | Ok _ -> failf "the field-shaped value fixture carries exactly one row"

(* The grammar as a class, not shapes: generated valid rows round-trip exactly
   whatever field-shaped text their quoted values carry, and every generated
   corruption is a malformed row. *)
let horizon_value_tokens =
  [ ":owner \"QP001\""; ":horizon \"x\""; ":discharged true";
    ":discharge-check \"QP001\""; ":discharge-date \"2026-01-01\"";
    ":class \"run\""; "\\\""; " prose "; "{}"; ":discharged"; ":owner" ]

let gen_horizon_text =
  QCheck.Gen.(
    let token = oneof (List.map return horizon_value_tokens) in
    map
      (fun tokens -> "h " ^ String.concat " " tokens)
      (list_size (int_range 0 6) token))

let gen_row =
  QCheck.Gen.(
    let klass =
      oneof (List.map return [ "property"; "run"; "plain-def"; "action"; "futureClass" ])
    in
    let code =
      oneof (List.map return [ "QP001"; "QL006"; "QP008"; "" ])
    in
    let owner = oneof [ return None; map (fun c -> Some c) code ] in
    let discharged = bool in
    let check = oneof [ return None; map (fun c -> Some c) code ] in
    let date =
      oneof
        [ return None;
          map
            (fun d -> Some d)
            (oneof
               (List.map return
                  [ "2026-01-01"; "2024-02-29"; "2026-13-45" ])) ]
    in
    let horizon = gen_horizon_text in
    map
      (fun ((((klass, owner), discharged), (check, date)), horizon) ->
        { Horizons.klass; owner; horizon; discharged; discharge_check = check;
          discharge_date = date })
      (pair (pair (pair (pair klass owner) discharged) (pair check date)) horizon))

let quote v = Printf.sprintf "%S" v

let render_row ?(owner_dup = false) (r : Horizons.row) =
  let owner =
    match r.Horizons.owner with None -> "nil" | Some c -> quote c
  in
  let owner_field =
    if owner_dup then Printf.sprintf " :owner %s :owner %s" owner owner
    else Printf.sprintf " :owner %s" owner
  in
  let check =
    match r.Horizons.discharge_check with
    | None -> ""
    | Some c -> " :discharge-check " ^ quote c
  in
  let date =
    match r.Horizons.discharge_date with
    | None -> ""
    | Some d -> " :discharge-date " ^ quote d
  in
  Printf.sprintf "{:class %s%s :horizon %s :discharged %b%s%s}"
    (quote r.Horizons.klass) owner_field (quote r.Horizons.horizon)
    r.Horizons.discharged check date

let string_of_row (r : Horizons.row) = render_row r

let corrupted_row i (r : Horizons.row) =
  let owner =
    match r.Horizons.owner with None -> "nil" | Some c -> quote c
  in
  let base =
    Printf.sprintf "{:class %s :owner %s :horizon %s :discharged %b}"
      (quote r.Horizons.klass) owner (quote r.Horizons.horizon)
      r.Horizons.discharged
  in
  match i with
  | 0 -> render_row ~owner_dup:true r
  | 1 ->
      Printf.sprintf
        "{:class %s :owner %s :horizon %s :horizon %s :discharged %b}"
        (quote r.Horizons.klass) owner (quote r.Horizons.horizon)
        (quote r.Horizons.horizon) r.Horizons.discharged
  | 2 ->
      Printf.sprintf "{:class %s :owner %s :horizon \"\" :discharged %b}"
        (quote r.Horizons.klass) owner r.Horizons.discharged
  | 3 ->
      Printf.sprintf "{:class %s :owner %s :horizon %s :discharged}"
        (quote r.Horizons.klass) owner (quote r.Horizons.horizon)
  | 4 ->
      Printf.sprintf "{:class %s :owner :horizon %s :discharged %b}"
        (quote r.Horizons.klass) (quote r.Horizons.horizon)
        r.Horizons.discharged
  | 5 -> String.sub base 0 (String.length base - 1) ^ " stray}"
  | _ ->
      Printf.sprintf "{:class %s :owner %s :horizon \"h :discharged true}"
        (quote r.Horizons.klass) owner

let prop_horizon_roundtrip =
  QCheck.Test.make ~count:300
    ~name:"horizons: a generated row round-trips exactly (field-shaped value text included)"
    QCheck.(make ~print:string_of_row gen_row)
    (fun r ->
      match Horizons.parse (render_row r ^ "\n") with
      | Error _ -> false
      | Ok [ parsed ] -> parsed = r
      | Ok _ -> false)

let prop_horizon_corruption_rejected =
  QCheck.Test.make ~count:300
    ~name:"horizons: a corrupted row is malformed, never a partial parse"
    QCheck.(pair (int_range 0 6) (make ~print:string_of_row gen_row))
    (fun (i, r) ->
      match Horizons.parse (corrupted_row i r ^ "\n") with
      | Error _ -> true
      | Ok _ -> false)

(* ---------- the remaining spec-mirror cells ---------- *)

(* The census over a fixture, shared by the admission cells. *)
let census_of name =
  let program = decode_fixture name in
  match program.Ir.modules with
  | [] -> failf "%s has no modules" name
  | m :: _ ->
      let symbols = Symbols.build ~resolution:program.Ir.resolution m in
      let ctx = Checks.{ program; module_ = m; symbols } in
      List.map (fun (d : Ir.declaration) -> d.Ir.name) (Checks.vals ctx)

(* qcalc i_plain_val_forms_admitted / i_coverage_exemption_is_admission:
   every plain val form - nullary or parameterised - is an admitted QP001
   subject, and the exemption is exercised only on a declaration the
   property check asks, so the val forms draw no coverage row. *)
let test_plain_val_forms_admitted () =
  Alcotest.(check bool) "a parameterised val is an admitted subject" true
    (List.mem "parameterisedVal" (census_of "gated_param_probe"));
  Alcotest.(check bool) "a parameterised val draws no coverage row" false
    (List.exists
       (fun (f : Finding.finding) ->
         has_substring f.Finding.message "`parameterisedVal`")
       (coverage_rows_for "gated_param_probe"))

(* irdecode i_unchecked_qualifier_requires_coverage: a qualifier no check
   knows is a coverage row, never a silent skip. *)
let test_coverage_rows_unknown_qualifier () =
  let raw = raw_fixture "clean" in
  let ir =
    replace_declaration "bound"
      (fun d -> replace_field "qualifier" (`String "futurequal") d)
      raw.ir
  in
  let program =
    expect_decode "an unknown qualifier still decodes"
      (decode_raw { raw with ir })
  in
  let rows = findings_for Finding.QP005 program in
  Alcotest.(check bool) "the unknown qualifier draws a coverage row" true
    (List.exists
       (fun (f : Finding.finding) ->
         has_substring f.Finding.message "unknown qualifier futurequal"
         && f.Finding.severity = Finding.Info
         && f.Finding.owner = None)
       rows)

(* irdecode i_every_uncheckable_decl_requires_coverage /
   i_coverage_only_for_unknown - the obligation pin. The implemented
   subdomain draws its rows (the gated, unowned and unknown classes, pinned
   by the cells above); the known non-subject kinds and an unqualified
   `def` are the owed rows the spec set records: they draw no row today,
   and this cell goes red the day that changes without the READMEs and the
   obligations table moving with it. *)
let test_coverage_rows_owed_set () =
  let rows = coverage_rows_for "clean" in
  List.iter
    (fun name ->
      Alcotest.(check bool) (name ^ " is an owed row, not emitted") false
        (List.exists
           (fun (f : Finding.finding) ->
             has_substring f.Finding.message ("`" ^ name ^ "`"))
           rows))
    [ "LIMIT"; "role"; "x" ];
  let raw = raw_fixture "clean" in
  let ir =
    replace_declaration "bound"
      (fun d -> replace_field "qualifier" (`String "def") d)
      raw.ir
  in
  let program =
    expect_decode "a plain def qualifier still decodes"
      (decode_raw { raw with ir })
  in
  Alcotest.(check bool) "a plain `def` draws a row (the unowned class)" true
    (List.exists
       (fun (f : Finding.finding) ->
         has_substring f.Finding.message "`bound`"
         && has_substring f.Finding.message "horizon-registry debt")
       (findings_for Finding.QP005 program));
  (* The unqualified def is the last owed row: a declaration whose
     qualifier field is absent decodes, and draws no row today. *)
  let unqualified =
    replace_declaration "bound"
      (fun d -> match d with
        | `Assoc fs -> `Assoc (List.filter (fun (k, _) -> k <> "qualifier") fs)
        | _ -> failf "expected a JSON object to strip the qualifier")
      raw.ir
  in
  let program =
    expect_decode "an unqualified def still decodes"
      (decode_raw { raw with ir = unqualified })
  in
  Alcotest.(check bool) "an unqualified def draws no row (the owed set)" false
    (List.exists
       (fun (f : Finding.finding) ->
         has_substring f.Finding.message "`bound`")
       (findings_for Finding.QP005 program))


(* ---------- report ---------- *)

let program_findings program =
  List.concat_map
    (fun (m : Ir.module_) ->
      let symbols = Symbols.build ~resolution:program.Ir.resolution m in
      Checks.run_ir_checks Checks.{ program; module_ = m; symbols })
    program.Ir.modules

let report_of name threshold =
  let program = decode_fixture name in
  Report.make ~spec_path:(name ^ ".qnt") ~quint_version:"0.33.1"
    ~ir_sha256:"deadbeef" ~parse_ms:12 ~mode:"ir" ~threshold program
    (program_findings program)

(* qcalc i_void_is_a_fail: a constant body is a fail and by itself sends
   the audit to exit 1 - never an exit-0 coverage row. *)
let test_qp001_void_is_a_fail () =
  let report = report_of "qp001_literal_false" `Fail in
  Alcotest.(check int) "a constant body alone sets exit 1" 1
    report.Report.exit_code;
  let qp001 = findings_for Finding.QP001 (decode_fixture "qp001_literal_false") in
  Alcotest.(check int) "no constant body is demoted to a coverage row" 0
    (count_severity Finding.Info qp001)

let json_field name = function
  | `Assoc fs -> ( match List.assoc_opt name fs with Some v -> v | None -> failf "no JSON field %s" name)
  | _ -> failf "expected JSON object"

let status_of_check doc id =
  match json_field "checks" doc with
  | `List checks ->
      List.find_map
        (fun c ->
          if json_field "id" c = `String id then
            match json_field "status" c with `String s -> Some s | _ -> None
          else None)
        checks
  | _ -> failf "checks is not a list"

(* A check row of one named module: a multi-module report carries one row per
   check per module, and [status_of_check] returns the first module's. *)
let status_of_check_in doc id module_name =
  match json_field "checks" doc with
  | `List checks ->
      List.find_map
        (fun c ->
          if
            json_field "id" c = `String id
            && json_field "module" c = `String module_name
          then
            match json_field "status" c with `String s -> Some s | _ -> None
          else None)
        checks
  | _ -> failf "checks is not a list"

let test_report_human () =
  let report = report_of "ql006_invariants" `Fail in
  let human = Report.human report in
  List.iter
    (fun id -> check_has_substring ("row " ^ id) id human)
    [ "QL001"; "QL002"; "QL003"; "QL004"; "QL005"; "QL006"; "QL007"; "QL008"; "QL009"; "QL010"; "QL011"; "QP001"; "QP002"; "QP005" ];
  check_has_substring "skipped rows named" "skipped (requires run)" human;
  check_has_substring "deferred row named" "deferred" human;
  check_has_substring "module header" "module Ql006Invariants" human;
  check_has_substring "top issues" "Top issues" human;
  Alcotest.(check int) "fail threshold exit 1" 1 report.Report.exit_code

(* The human renderer carries Info text on every row that
   has an Info finding, not only a Pass row - the JSON carries it regardless. *)
let test_report_mixed_severity_info () =
  let program = decode_fixture "clean" in
  let module_name =
    match program.Ir.modules with
    | m :: _ -> m.Ir.module_name
    | [] -> failf "clean fixture has no modules"
  in
  let module_span =
    match program.Ir.modules with
    | m :: _ -> m.Ir.module_span
    | [] -> failf "clean fixture has no modules"
  in
  let finding severity message =
    {
      Finding.check = Finding.QL004;
      severity;
      module_name;
      source = "clean.qnt";
      location = module_span;
      message;
      suggestion = None;
      owner = None;
    }
  in
  let findings =
    [
      finding Finding.Info
        "partial ITF evidence: analysed 1 of 5 sampled trace files (1 states)";
      finding Finding.Warn "action `b` was not exercised in 5 sampled traces";
    ]
  in
  let report =
    Report.make ~run_mode:true ~spec_path:"mixed.qnt" ~quint_version:"0.33.1"
      ~ir_sha256:"deadbeef" ~parse_ms:12 ~mode:"ir+run" ~threshold:`Fail program
      findings
  in
  let human = Report.human report in
  check_has_substring "warn row carries the Info message" "partial ITF evidence"
    human;
  check_has_substring "warn row still states the issue count" "issue(s)" human

let test_report_json () =
  let report = report_of "ql006_invariants" `Fail in
  let doc = Report.json report in
  let _ = json_field "tool" doc in
  let _ = json_field "spec" doc in
  let quint = json_field "quint" doc in
  Alcotest.(check string) "quint version" "0.33.1"
    (match json_field "version" quint with `String s -> s | _ -> failf "version not a string");
  let checks = match json_field "checks" doc with `List xs -> xs | _ -> failf "checks not a list" in
  Alcotest.(check int) "14 rows, one module (QP005 added)" 14 (List.length checks);
  Alcotest.(check bool) "the coverage-row check is present" true
    (List.exists (fun c -> json_field "id" c = `String "QP005"
                    && json_field "name" c = `String "coverage rows") checks);
  let statuses =
    List.map (fun c -> match json_field "status" c with `String s -> s | _ -> "") checks
  in
  Alcotest.(check bool) "QL005 deferred in words" true
    (List.exists (fun (c, s) -> s = "skipped" && json_field "id" c = `String "QL005") (List.combine checks statuses));
  let findings = match json_field "findings" doc with `List xs -> xs | _ -> failf "findings" in
  List.iter
    (fun f ->
      let _ = json_field "check" f in
      let _ = json_field "severity" f in
      let _ = json_field "module" f in
      let _ = json_field "start" f in
      let _ = json_field "end" f in
      let _ = json_field "message" f in
      let _ = json_field "suggestion" f in
      ())
    findings;
  let summary = json_field "summary" doc in
  (* Findings grouped by source, and the dedup accounting. *)
  let grouped =
    match json_field "sources" doc with
    | `List xs -> xs
    | _ -> failf "sources is not a list"
  in
  let group_source g =
    match json_field "source" g with
    | `String s -> s
    | _ -> failf "source group has no source string"
  in
  let group_findings g =
    match json_field "findings" g with
    | `List xs -> xs
    | _ -> failf "source group has no findings list"
  in
  let grouped_findings = List.concat_map group_findings grouped in
  Alcotest.(check int) "every finding is grouped exactly once"
    (List.length findings)
    (List.length grouped_findings);
  Alcotest.(check bool) "each group's findings carry the group's source" true
    (List.for_all
       (fun g ->
         List.for_all
           (fun j -> json_field "source" j = `String (group_source g))
           (group_findings g))
       grouped);
  let dedup = json_field "dedup" doc in
  let int_field name =
    match json_field name dedup with
    | `Int n -> n
    | _ -> failf "dedup.%s is not an integer" name
  in
  Alcotest.(check int) "dedup.reported matches the findings array"
    (List.length findings) (int_field "reported");
  Alcotest.(check int) "dedup accounting adds up"
    (int_field "emitted")
    (int_field "reported" + int_field "removed");
  (match json_field "fail" summary with `Int n -> Alcotest.(check bool) "summary fail > 0" true (n > 0) | _ -> failf "fail count")
  ;
  Alcotest.(check int) "exit field" 1 (match json_field "exit" doc with `Int n -> n | _ -> failf "exit")

(* Every finding names the source file its span belongs to.
   The fixture's orphan span is moved to a second source: the finding then
   carries the imported path in the record, the JSON and the human line. *)
let test_report_source_imported () =
  let raw = raw_fixture "ql009_step" in
  let key = entry_key raw.ir "b" in
  let map =
    raw.map |> add_source (imported_spec "imported_ok")
    |> set_span_source key 1
    |> set_span_end key 300
  in
  let program =
    expect_decode "imported finding span" (decode_raw { raw with map })
  in
  let findings = program_findings program in
  let ql009 =
    List.filter (fun f -> f.Finding.check = Finding.QL009) findings
  in
  Alcotest.(check int) "one QL009 finding" 1 (List.length ql009);
  Alcotest.(check string) "finding source is the imported file"
    "fixtures/specs/imported_ok.qnt" (List.hd ql009).Finding.source;
  let report =
    Report.make ~spec_path:"ql009_step.qnt" ~quint_version:"0.33.1"
      ~ir_sha256:"deadbeef" ~parse_ms:12 ~mode:"ir" ~threshold:`Fail program
      findings
  in
  let doc = Report.json report in
  let jsons =
    match json_field "findings" doc with
    | `List xs -> xs
    | _ -> failf "findings is not a list"
  in
  Alcotest.(check bool) "every JSON finding carries a source string" true
    (jsons <> []
    && List.for_all
         (fun j ->
           match json_field "source" j with
           | `String s -> s <> ""
           | _ -> false)
         jsons);
  Alcotest.(check string) "JSON names the imported file"
    "fixtures/specs/imported_ok.qnt"
    (match json_field "source" (List.hd jsons) with
    | `String s -> s
    | _ -> failf "source field is not a string");
  check_has_substring "human line names the imported file" "imported_ok.qnt"
    (Report.human report)

(* One finding per (check, severity, source, span-start,
   message). A definition reached through two import paths is analysed twice
   in the IR module list; the report emits its findings once, in a
   source/span/check order that does not depend on module iteration order. *)
let test_report_dedup_same_definition () =
  let program = decode_fixture "ql009_step" in
  let m = List.hd program.Ir.modules in
  let doubled = { program with Ir.modules = m :: program.Ir.modules } in
  let findings = program_findings doubled in
  Alcotest.(check bool) "the duplicated module emits every finding twice" true
    (List.length findings > 0 && List.length findings mod 2 = 0);
  let report =
    Report.make ~spec_path:"ql009_step.qnt" ~quint_version:"0.33.1"
      ~ir_sha256:"deadbeef" ~parse_ms:12 ~mode:"ir" ~threshold:`Fail doubled
      findings
  in
  Alcotest.(check int) "every finding reported once"
    (List.length findings / 2)
    (List.length report.Report.findings);
  Alcotest.(check int) "the pre-dedup emission count is carried"
    (List.length findings)
    report.Report.emitted;
  (* Order-independent: reversing the module iteration order gives the same
     reported list, byte for byte. *)
  let reversed = { program with Ir.modules = List.rev doubled.Ir.modules } in
  let report_reversed =
    Report.make ~spec_path:"ql009_step.qnt" ~quint_version:"0.33.1"
      ~ir_sha256:"deadbeef" ~parse_ms:12 ~mode:"ir" ~threshold:`Fail reversed
      (program_findings reversed)
  in
  Alcotest.(check string) "dedup does not depend on module order"
    (Yojson.Safe.to_string (json_field "findings" (Report.json report)))
    (Yojson.Safe.to_string (json_field "findings" (Report.json report_reversed)))

(* ---------- status vocabulary and the dedup seam pin ---------- *)

let ir_span start finish =
  {
    Ir.start_pos = { Ir.line = 0; column = start; index = start };
    end_pos = { Ir.line = 0; column = finish; index = finish };
  }

(* A module whose defining file is not the analysed spec gets no QL009
   finding. Its QL009 row is `skipped` with a scope reason in the JSON and in
   words in the human table, and summary.skipped counts it. The module span is
   moved to the imported fixture, so every other check still classifies the
   module and the report has one non-entry module. *)
let scoped_module_program () =
  let raw = raw_fixture "ql009_step" in
  let key = module_key raw.ir in
  let own_end = last_brace_offset "imported_ok" in
  let map =
    raw.map
    |> add_source (imported_spec "imported_ok")
    |> set_span_source key 1
    |> set_span_end key own_end
  in
  expect_decode "imported module" (decode_raw { raw with map })

let test_report_ql009_scope_skipped () =
  let program = scoped_module_program () in
  let findings = program_findings program in
  let report =
    Report.make ~spec_path:"ql009_step.qnt" ~quint_version:"0.33.1"
      ~ir_sha256:"deadbeef" ~parse_ms:12 ~mode:"ir" ~threshold:`Fail program
      findings
  in
  let doc = Report.json report in
  Alcotest.(check (option string)) "imported module QL009 is skipped"
    (Some "skipped") (status_of_check doc "QL009");
  let summary = json_field "summary" doc in
  Alcotest.(check int) "summary.skipped counts the scoped row" 6
    (match json_field "skipped" summary with
    | `Int n -> n
    | _ -> failf "skipped count is not an integer");
  check_has_substring "human row states the scope reason" "out of scope"
    (Report.human report)

(* Control: linting the helper directly keeps its QL009 row and its
   `warn` status; the scope skip is relative to the analysed spec. *)
let test_report_ql009_entry_keeps_warn () =
  let doc = Report.json (report_of "ql009_step" `Fail) in
  Alcotest.(check (option string)) "the entry module keeps its warn status"
    (Some "warn") (status_of_check doc "QL009")

(* Every serialised finding carries a start and an end. The location is
   total, so a module-level finding serialises the module span. *)
let test_report_findings_always_carry_spans () =
  let program = decode_fixture "clean" in
  let m = List.hd program.Ir.modules in
  let finding =
    {
      Finding.check = Finding.QL004;
      severity = Finding.Info;
      module_name = m.Ir.module_name;
      source = "clean.qnt";
      location = m.Ir.module_span;
      message = "coverage note";
      suggestion = None;
      owner = None;
    }
  in
  let report =
    Report.make ~spec_path:"clean.qnt" ~quint_version:"0.33.1"
      ~ir_sha256:"deadbeef" ~parse_ms:12 ~mode:"ir" ~threshold:`Fail program
      [ finding ]
  in
  let jsons =
    match json_field "findings" (Report.json report) with
    | `List xs -> xs
    | _ -> failf "findings is not a list"
  in
  Alcotest.(check int) "the crafted finding serialises" 1 (List.length jsons);
  let is_position = function
    | `Assoc fs ->
        List.mem_assoc "line" fs && List.mem_assoc "col" fs
        && List.mem_assoc "index" fs
    | _ -> false
  in
  List.iter
    (fun j ->
      Alcotest.(check bool) "start is a position object" true
        (is_position (json_field "start" j));
      Alcotest.(check bool) "end is a position object" true
        (is_position (json_field "end" j)))
    jsons

(* Maintenance seam: if two findings share the dedup key, no third
   finding sorts strictly between them, and normalise collapses the key group
   and only it. Severity is a function of the check and message in production,
   so a row sharing the sort prefix shares the key. *)
let seam_finding ~module_name ~check ~severity ~message ~src ~start ~finish () =
  {
    Finding.check;
    severity;
    module_name;
    source = src;
    location = ir_span start finish;
    message;
    suggestion = None;
    owner = None;
  }

let test_report_dedup_seam () =
  let key_group =
    [
      seam_finding ~module_name:"Alpha" ~check:Finding.QL001
        ~severity:Finding.Warn ~message:"same message" ~src:"x.qnt" ~start:10
        ~finish:20 ();
      seam_finding ~module_name:"Omega" ~check:Finding.QL001
        ~severity:Finding.Warn ~message:"same message" ~src:"x.qnt" ~start:10
        ~finish:25 ();
      seam_finding ~module_name:"Beta" ~check:Finding.QL001
        ~severity:Finding.Warn ~message:"same message" ~src:"x.qnt" ~start:10
        ~finish:30 ();
    ]
  in
  let outsiders =
    [
      (* before the group by message *)
      seam_finding ~module_name:"Alpha" ~check:Finding.QL001
        ~severity:Finding.Warn ~message:"aaa" ~src:"x.qnt" ~start:10 ~finish:20
        ();
      (* after the group by check id *)
      seam_finding ~module_name:"Alpha" ~check:Finding.QL002
        ~severity:Finding.Warn ~message:"same message" ~src:"x.qnt" ~start:10
        ~finish:20 ();
      (* before the group by source path *)
      seam_finding ~module_name:"Alpha" ~check:Finding.QL001
        ~severity:Finding.Warn ~message:"same message" ~src:"w.qnt" ~start:5
        ~finish:5 ();
    ]
  in
  let findings = key_group @ outsiders in
  let between a c b =
    Finding.compare_report_order a c < 0 && Finding.compare_report_order c b < 0
  in
  List.iter
    (fun a ->
      List.iter
        (fun b ->
          if Finding.same_finding a b then
            List.iter
              (fun c ->
                if (not (Finding.same_finding a c)) && between a c b then
                  failf "a distinct finding sorts inside the dedup key group")
              findings)
        findings)
    findings;
  let normalised = Finding.normalise findings in
  Alcotest.(check int) "one row per key plus the outsiders" 4
    (List.length normalised);
  let key_survivors =
    List.filter (fun f -> List.memq f normalised) key_group
  in
  Alcotest.(check int) "the key group collapses to one row" 1
    (List.length key_survivors);
  List.iter
    (fun f ->
      Alcotest.(check bool) "every outsider survives" true
        (List.memq f normalised))
    outsiders

let test_exit_codes_and_thresholds () =
  let clean = report_of "clean" `Fail in
  Alcotest.(check int) "clean exits 0" 0 clean.Report.exit_code;
  let warns = report_of "ql001_thin" `Fail in
  Alcotest.(check int) "warn-only exits 0 at fail threshold" 0 warns.Report.exit_code;
  let warns_strict = report_of "ql001_thin" `Warn in
  Alcotest.(check int) "warn trips the warn threshold" 1 warns_strict.Report.exit_code;
  let fail = report_of "qp001_literal_false" `Fail in
  Alcotest.(check int) "fail exits 1" 1 fail.Report.exit_code

let check_ids doc =
  match json_field "checks" doc with
  | `List checks ->
      List.map
        (fun c ->
          match json_field "id" c with
          | `String s -> s
          | _ -> failf "check id is not a string")
        checks
  | _ -> failf "checks is not a list"

(* The JSON checks array order is pinned, per module. *)
let test_report_check_order () =
  let doc = Report.json (report_of "ql006_invariants" `Fail) in
  let expected = List.map Finding.string_of_check Finding.all_checks in
  Alcotest.(check (list string)) "checks array order" expected (check_ids doc)

(* QP003 is defined-but-silent; no dedicated zombie can hide in a
   row count because the id is asserted absent by name. *)
let test_qp003_absent () =
  let program = decode_fixture "qp003_fwd" in
  let findings = run_checks program in
  Alcotest.(check int) "no QP003 finding" 0
    (List.length (List.filter (fun f -> f.Finding.check = Finding.QP003) findings));
  let doc = Report.json (report_of "qp003_fwd" `Fail) in
  Alcotest.(check bool) "no QP003 check row" false (List.mem "QP003" (check_ids doc));
  let report = report_of "qp003_fwd" `Fail in
  Alcotest.(check int) "fwd shape exits 0" 0 report.Report.exit_code

(* ---------- pipeline (requires quint) ---------- *)

let quint_available () =
  match Quint_parse.resolve ~quint:None with Ok _ -> true | Error _ -> false

let fixture_path name =
  Filename.concat (Sys.getcwd ()) ("fixtures/specs/" ^ name ^ ".qnt")

let with_pipeline name f =
  if not (quint_available ()) then Alcotest.skip ()
  else
    match Lint.run { Lint.quint = None; threshold = `Fail } (fixture_path name) with
    | Ok result -> f result
    | Error error ->
        failf "pipeline failed: %s" (Analysis.describe ~quint_path:"quint" error)

let test_pipeline_clean () =
  with_pipeline "clean" (fun result ->
      Alcotest.(check int) "clean pipeline exit 0" 0 result.Lint.report.Report.exit_code;
      check_has_substring "human report" "module Clean" result.Lint.human;
      Alcotest.(check bool) "a clean report never says fix the fails" false
        (has_substring result.Lint.human "Fix the fails above"))

let test_pipeline_fail () =
  with_pipeline "qp001_literal_false" (fun result ->
      Alcotest.(check int) "fail pipeline exit 1" 1 result.Lint.report.Report.exit_code)

let findings_of result = result.Lint.report.Report.findings

let source_basename (f : Finding.finding) = Filename.basename f.Finding.source

(* Attribution is the defining file at every import depth,
   not only one level. The leaf's QP002 finding names the leaf file. *)
let test_pipeline_attribution_two_levels () =
  with_pipeline "unit_chain_entry" (fun result ->
      let leaf_rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QP002
            && f.Finding.module_name = "UnitLeaf")
          (findings_of result)
      in
      Alcotest.(check int) "the leaf finding is reported once" 1
        (List.length leaf_rows);
      Alcotest.(check string) "two-level import attribution names the leaf file"
        "unit_leaf.qnt"
        (source_basename (List.hd leaf_rows)))

(* A finding in an imported module is reported once,
   against that module's file. *)
let test_pipeline_import_reported_once () =
  with_pipeline "unit_entry" (fun result ->
      let helper_rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QP002
            && f.Finding.module_name = "UnitHelper")
          (findings_of result)
      in
      Alcotest.(check int) "two helper declarations, two rows" 2
        (List.length helper_rows);
      Alcotest.(check bool) "every helper row names the helper file" true
        (List.for_all
           (fun f -> source_basename f = "unit_helper.qnt")
           helper_rows))

(* QL009 asks a runnable-unit question, so it
   classifies only the entry module. The imported helper gets no QL009 row;
   linting the helper directly keeps its row (documented asymmetry). *)
let test_pipeline_ql009_entry_only () =
  with_pipeline "unit_entry" (fun result ->
      let helper_rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL009
            && f.Finding.module_name = "UnitHelper")
          (findings_of result)
      in
      Alcotest.(check int) "no QL009 row for the imported helper" 0
        (List.length helper_rows);
      let entry_rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL009
            && f.Finding.module_name = "UnitEntry")
          (findings_of result)
      in
      Alcotest.(check int) "the runnable entry has no QL009 row" 0
        (List.length entry_rows));
  with_pipeline "unit_helper" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL009
            && f.Finding.module_name = "UnitHelper")
          (findings_of result)
      in
      Alcotest.(check int) "the helper as entry keeps its QL009 row" 1
        (List.length rows);
      check_has_substring "the helper entry row is the no-step class"
        "no `step` action" (List.hd rows).Finding.message;
      Alcotest.(check (option string)) "the helper entry row status is warn"
        (Some "warn")
        (status_of_check (Report.json result.Lint.report) "QL009"))

let test_pipeline_cache () =
  if not (quint_available ()) then Alcotest.skip ()
  else begin
    Ir_facts.reset ();
    let path = fixture_path "clean" in
    (match Lint.run { Lint.quint = None; threshold = `Fail } path with
    | Ok _ -> ()
    | Error e -> failf "first run: %s" (Analysis.describe ~quint_path:"quint" e));
    (match Lint.run { Lint.quint = None; threshold = `Fail } path with
    | Ok _ -> ()
    | Error e -> failf "second run: %s" (Analysis.describe ~quint_path:"quint" e));
    Alcotest.(check int) "parse-once-per-process" 1 !Ir_facts.parse_count
  end

let test_pipeline_errors () =
  let expect label pred run =
    match run with
    | Ok _ -> failf "%s: expected an analysis error" label
    | Error error -> if not (pred error) then failf "%s: unexpected error" label
  in
  expect "missing file"
    (function Analysis.Io _ -> true | _ -> false)
    (Lint.run { Lint.quint = None; threshold = `Fail } "fixtures/specs/no_such_spec.qnt");
  expect "non-ascii"
    (function Analysis.Non_ascii _ -> true | _ -> false)
    (Lint.run { Lint.quint = None; threshold = `Fail } (fixture_path "bad_nonascii"));
  if quint_available () then
    expect "parse failure"
      (function Analysis.Parse_failed _ -> true | _ -> false)
      (Lint.run { Lint.quint = None; threshold = `Fail } (fixture_path "bad_parse"))

(* The CI environment installs the library but not quint. A non-ASCII
   source is refused before the tool needs quint, so the classification
   follows the input, never PATH. An ASCII source without quint stays the
   missing-quint error. *)
let test_pipeline_non_ascii_without_quint () =
  let saved_path = Sys.getenv_opt "PATH" in
  let restore () =
    match saved_path with
    | Some path -> Unix.putenv "PATH" path
    | None -> Unix.putenv "PATH" ""
  in
  Fun.protect
    ~finally:restore
    (fun () ->
      Unix.putenv "PATH" "/nonexistent-quint-path";
      let describe = Analysis.describe ~quint_path:"quint" in
      (match
         Lint.run { Lint.quint = None; threshold = `Fail }
           (fixture_path "bad_nonascii")
       with
      | Error (Analysis.Non_ascii _) -> ()
      | Error error ->
          failf "non-ASCII input without quint classified as %s" (describe error)
      | Ok _ -> failf "non-ASCII input produced a report without quint");
      match
        Lint.run { Lint.quint = None; threshold = `Fail } (fixture_path "clean")
      with
      | Error (Analysis.Internal _) -> ()
      | Error error ->
          failf "an ASCII input without quint classified as %s" (describe error)
      | Ok _ -> failf "an ASCII input produced a report without quint")

let masked_doc doc =
  match json_field "quint" doc with
  | `Assoc fs ->
      replace_field "quint"
        (`Assoc (("parse_ms", `Int 0) :: List.remove_assoc "parse_ms" fs))
        doc
  | _ -> failf "quint field is not an object"

let lint_json name =
  match Lint.run { Lint.quint = None; threshold = `Fail } (fixture_path name) with
  | Ok result -> Report.json result.Lint.report
  | Error error ->
      failf "pipeline failed: %s" (Analysis.describe ~quint_path:"quint" error)

(* The stability claim, as a two-run cell. The whole JSON
   document is compared with the only varying field (quint.parse_ms) masked;
   the findings and summary subvalues are compared byte for byte. *)
let test_report_two_run_stability () =
  if not (quint_available ()) then Alcotest.skip ()
  else begin
    Ir_facts.reset ();
    let a = lint_json "ql006_invariants" in
    Ir_facts.reset ();
    let b = lint_json "ql006_invariants" in
    Alcotest.(check string) "whole JSON stable with parse_ms masked"
      (Yojson.Safe.to_string (masked_doc a))
      (Yojson.Safe.to_string (masked_doc b));
    Alcotest.(check string) "findings byte-equal"
      (Yojson.Safe.to_string (json_field "findings" a))
      (Yojson.Safe.to_string (json_field "findings" b));
    Alcotest.(check string) "summary byte-equal"
      (Yojson.Safe.to_string (json_field "summary" a))
      (Yojson.Safe.to_string (json_field "summary" b))
  end

(* ---------- full subcommand (run-driving end to end) ---------- *)

let full_config =
  Lint.
    {
      max_samples = 5;
      max_steps = 5;
      seed = Some "0x2";
      run_timeout_s = 120.0;
      invariants = [];
    }

let with_full ?(invariants = []) name f =
  if not (quint_available ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = invariants }
        (fixture_path name)
    with
    | Ok result -> f result
    | Error error ->
        failf "full pipeline failed: %s"
          (Analysis.describe ~quint_path:"quint" error)

let test_full_clean () =
  with_full ~invariants:[ "belowLimit" ] "full_clean" (fun result ->
      Alcotest.(check int) "clean full exit 0" 0
        result.Lint.report.Report.exit_code;
      check_has_substring "mode ir+run" "mode ir+run" result.Lint.human;
      check_has_substring "sample pins in the report"
        "run: backend rust, samples 5, steps 5, seed 0x2" result.Lint.human;
      let doc = Report.json result.Lint.report in
      List.iter
        (fun id ->
          Alcotest.(check (option string))
            (id ^ " ran") (Some "pass") (status_of_check doc id))
        [ "QL004"; "QL007"; "QL010"; "QL011" ])

(* The 0.34 drive, for the cells that pin a 0.34-only behaviour: the suite
   runs under both quint versions, so the cell skips under 0.33. *)
let suite_drive_034 () =
  match Quint_parse.resolve ~quint:None with
  | Error _ -> false
  | Ok quint -> (
      match Quint_parse.version ~quint ~timeout_s:120.0 with
      | None -> false
      | Some version -> (
          match Run_checks.parse_version_pair version with
          | Some (major, minor) -> major > 0 || (major = 0 && minor >= 34)
          | None -> false))

(* The QNT501 non-enumerable skip row: the observation drive emits the named
   info row for an unbounded quantifier, the bounded declaration still runs,
   and the row alone never fails the run, even under --fail-on=warn. *)
let unbounded_receipt name =
  "observation skipped: unbounded quantifier, QNT501, " ^ name

let test_full_observation_unbounded_skip () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Warn }
        { full_config with Lint.invariants = [ "bounded" ] }
        (fixture_path "full_unbounded_quantifier")
    with
    | Error error ->
        failf "full pipeline failed: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "skip row alone exits 0 under --fail-on=warn" 0
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "unboundedLaw" in
        check_has_substring "the receipt is printed" receipt result.Lint.human;
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "one exact receipt row" 1 (List.length rows);
        let row = List.hd rows in
        Alcotest.(check bool) "the skip row is QL004 info" true
          (row.Finding.check = Finding.QL004
          && row.Finding.severity = Finding.Info);
        let doc = Report.json result.Lint.report in
        let summary = json_field "summary" doc in
        (match json_field "info" summary with
        | `Int n -> Alcotest.(check bool) "counted in summary.info" true (n >= 1)
        | _ -> failf "summary.info is not an integer");
        Alcotest.(check (option string)) "the bounded declaration still runs"
          (Some "pass") (status_of_check doc "QL004")

(* A supplied invariant whose quantifier is unbounded takes the same named
   skip row at QL010 and QL011; the row stays info and the run exits 0 under
   --fail-on=warn. *)
let test_full_invariant_unbounded_skip () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Warn }
        { full_config with Lint.invariants = [ "unboundedLaw" ] }
        (fixture_path "full_unbounded_quantifier")
    with
    | Error error ->
        failf "full pipeline failed: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "supplied unbounded invariant exits 0" 0
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "unboundedLaw" in
        check_has_substring "the receipt is printed" receipt result.Lint.human;
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "QL004, QL010 and QL011 carry the skip row" 3
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info);
            Alcotest.(check bool) "one of the driven checks" true
              (f.Finding.check = Finding.QL004
              || f.Finding.check = Finding.QL010
              || f.Finding.check = Finding.QL011))
          rows

(* Per-observation skip, not per-run: the unbounded observation records its
   skip row while an observation that enumerates fine still fails QL004. *)
let test_full_observation_violated_skip () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "full_observation_violated" (fun result ->
        Alcotest.(check int) "the violated observation exits 1" 1
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "unboundedLaw" in
        check_has_substring "the skip row is printed" receipt result.Lint.human;
        Alcotest.(check int) "the skip row is present" 1
          (List.length
             (List.filter
                (fun (f : Finding.finding) -> f.Finding.message = receipt)
                (findings_of result)));
        Alcotest.(check bool) "the bounded violation is still a QL004 fail"
          true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL004
               && f.Finding.severity = Finding.Fail
               && has_substring f.Finding.message "deeplyTicked")
             (findings_of result)))

(* A different observation error class still fails the run: a runtime error
   in an observation is analysis-incomplete (exit 2), never a skip row. *)
let test_full_observation_error_not_skip () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "full_observation_error")
    with
    | Ok _ -> failf "a non-QNT501 observation error must fail the run"
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the error class is named" "QNT503" text;
        Alcotest.(check bool) "no skip row for a runtime error" false
          (has_substring text "observation skipped")

(* The skip row is tied to the declaration the refusal names: a bounded
   observation whose drive quint refuses because of an unbounded SIBLING's
   auto-check is every other observation failure. The run reports the
   refusal and no receipt claims the bounded declaration was skipped. *)
let test_full_observation_skip_tied_to_declaration () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "co_observation_mixed")
    with
    | Ok _ -> failf "a refused bounded drive must fail the run"
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the bounded drive's refusal is named"
          "the observation run for `bounded` did not execute" text;
        Alcotest.(check bool) "no skip row for the bounded observation" false
          (has_substring text
             "observation skipped: unbounded quantifier, QNT501, bounded");
        Alcotest.(check bool) "no skip row survives the failed run" false
          (has_substring text "observation skipped")

(* The init-layer skip row: a declared observation with an unbounded quantifier
   makes quint's init auto-check refuse with QNT501. The auditor emits the
   exact init receipt, marks action coverage with the same named-skip
   treatment, proceeds to its own drives and exits 0 when the rest is clean. *)
let init_observation_receipt name =
  "init observation auto-check skipped: unbounded quantifier, QNT501, " ^ name

let action_coverage_receipt name =
  "action coverage skipped: unbounded quantifier, QNT501, " ^ name

let test_full_declared_observation_init_skip () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "declared_observation_unbounded")
    with
    | Error error ->
        failf "full pipeline failed: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let findings = findings_of result in
        Alcotest.(check int) "no fail finding: the rest is clean" 0
          (count_severity Finding.Fail findings);
        Alcotest.(check int) "the run exits 0 under the default threshold" 0
          result.Lint.report.Report.exit_code;
        let receipt = init_observation_receipt "unbounded" in
        check_has_substring "the init receipt is printed" receipt
          result.Lint.human;
        let receipt_rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            findings
        in
        Alcotest.(check int) "the init receipt is on QL007 and QL010" 2
          (List.length receipt_rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "the init skip row is info" true
              (f.Finding.severity = Finding.Info);
            Alcotest.(check bool) "the init skip row is QL007 or QL010" true
              (f.Finding.check = Finding.QL007
              || f.Finding.check = Finding.QL010))
          receipt_rows;
        Alcotest.(check bool) "QL007 carries the init receipt" true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL007 && f.Finding.message = receipt)
             receipt_rows);
        let coverage_receipt = action_coverage_receipt "unbounded" in
        check_has_substring "the coverage receipt is printed" coverage_receipt
          result.Lint.human;
        Alcotest.(check bool) "action coverage carries the named skip" true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL004
               && f.Finding.severity = Finding.Info
               && f.Finding.message = coverage_receipt)
             findings);
        let observation_receipt = unbounded_receipt "unbounded" in
        Alcotest.(check bool) "the observation drive skip row is present" true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.message = observation_receipt)
             findings);
        let doc = Report.json result.Lint.report in
        let summary = json_field "summary" doc in
        (match json_field "info" summary with
        | `Int n ->
            Alcotest.(check bool) "the skip rows are counted in summary.info"
              true
              (n >= List.length receipt_rows + 2)
        | _ -> failf "summary.info is not an integer");
        Alcotest.(check bool) "no QL007 init raises an error finding" false
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL007
               && f.Finding.severity = Finding.Fail
               && has_substring f.Finding.message "raises an error")
             findings)

(* Every other init failure keeps its teeth: a false init still fails QL007
   with exit 1 and no init skip row. *)
let test_full_init_failure_no_skip () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full ~invariants:[ "inRange" ] "full_init_false" (fun result ->
        Alcotest.(check int) "false init still exits 1" 1
          result.Lint.report.Report.exit_code;
        let findings = findings_of result in
        Alcotest.(check bool) "QL007 still fails" true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL007
               && f.Finding.severity = Finding.Fail)
             findings);
        Alcotest.(check bool) "no init skip row on a false init" false
          (List.exists
             (fun (f : Finding.finding) ->
               has_substring f.Finding.message
                 "init observation auto-check skipped")
             findings))

(* The cross-file tie: a refusal's line number binds only within
   the file the refusal cites. A bounded local declaration whose own line
   matches an imported unbounded observation's refusal line takes no skip
   row; the drive keeps the run's failure. *)
let test_full_crossfile_no_skip_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "crossfile_tie_entry")
    with
    | Ok _ -> failf "the cross-file refusal must not emit a skip row"
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the refusal is named"
          "the observation run for `candidate` did not execute" text;
        Alcotest.(check bool) "no skip row across the file boundary" false
          (has_substring text "QNT501, candidate")

(* The supplied-invariant cross-file variant: the same cross-file refusal
   driven through --invariant keeps the run's failure on every run-driving
   check and names no skip row for the local val. *)
let test_full_crossfile_invariant_no_skip_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "law" ] }
        (fixture_path "crossfile_tie_invariant_entry")
    with
    | Ok _ -> failf "the cross-file refusal must not emit a skip row"
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the refusal is named" "`law` did not execute" text;
        Alcotest.(check bool) "no skip row across the file boundary" false
          (has_substring text "QNT501, law")

(* Per-observation accounting: two unbounded observations in one
   module each take their own named skip row, and the run's exit reflects
   the auditor's own verdicts - rc 0 when the rest is clean. *)
let test_full_two_unbounded_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "two_unbounded_observations")
    with
    | Error error ->
        failf "the two-unbounded module must drive to its own rows: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "two unbounded observations exit 0" 0
          result.Lint.report.Report.exit_code;
        check_has_substring "the receipt is printed"
          (unbounded_receipt "obs") result.Lint.human;
        check_has_substring "the second receipt is printed"
          (unbounded_receipt "obsLaw") result.Lint.human;
        let findings = findings_of result in
        List.iter
          (fun name ->
            let rows =
              List.filter
                (fun (f : Finding.finding) ->
                  f.Finding.message = unbounded_receipt name)
                findings
            in
            Alcotest.(check int) ("one exact receipt row for " ^ name) 1
              (List.length rows);
            List.iter
              (fun (f : Finding.finding) ->
                Alcotest.(check bool) "info severity" true
                  (f.Finding.severity = Finding.Info);
                Alcotest.(check bool) "the QL004 drive carries the row" true
                  (f.Finding.check = Finding.QL004))
              rows)
          [ "obs"; "obsLaw" ];
        Alcotest.(check bool) "no run failure for the second drive" false
          (List.exists
             (fun (f : Finding.finding) ->
               has_substring f.Finding.message "did not execute")
             findings)

(* Provenance: a supplied invariant declared in an imported module
   composes an unbounded law from its own module. The skip accounting
   follows the declaration's provenance, not the import path: the drive
   takes the named skip row regardless of the helper in between. *)
let test_full_helper_routed_skip_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "helper_routed_entry")
    with
    | Error error ->
        failf "the routed supplied invariant must take its skip row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let findings = findings_of result in
        let receipt = unbounded_receipt "supplied" in
        check_has_substring "the receipt is printed" receipt
          result.Lint.human;
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            findings
        in
        Alcotest.(check int) "the skip row prints on QL010 and QL011" 2
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info);
            Alcotest.(check bool) "a supplied-invariant drive carries the row"
              true
              (f.Finding.check = Finding.QL010 || f.Finding.check = Finding.QL011))
          rows

(* The skip row a drive earns is tied to the refusal's location, line and
   column, inside the declaration's own span. Two declarations sharing one
   source line do not share a span: the bounded declaration takes no row;
   the failure reports as any other refused drive. *)
let assert_no_receipt label name text findings =
  let receipt = unbounded_receipt name in
  let init_receipt = init_observation_receipt name in
  let named f =
    has_substring f.Finding.message receipt
    || has_substring f.Finding.message init_receipt
  in
  Alcotest.(check bool) (label ^ ": no bounded receipt in findings") false
    (List.exists named findings);
  Alcotest.(check bool) (label ^ ": no bounded receipt in the text") false
    (has_substring text receipt || has_substring text init_receipt)

let test_full_sameline_no_false_skip_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "sameline_observation")
    with
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the bounded refusal is named" "bounded" text;
        assert_no_receipt "sameline" "bounded" text []
    | Ok result ->
        Alcotest.(check bool) "the bounded declaration takes no false row" false
          (List.exists
             (fun (f : Finding.finding) ->
               has_substring f.Finding.message
                 (unbounded_receipt "bounded")
               || has_substring f.Finding.message
                    (init_observation_receipt "bounded"))
             (findings_of result));
        Alcotest.(check bool) "the refusal is not a silent success" true
          (result.Lint.report.Report.exit_code <> 0)

(* The same line with the unbounded observation first: the bounded sibling's
   drive is refused by the sibling's quantifier and keeps the run's failure;
   the unbounded declaration's own span contains the refusal. *)
let test_full_sameline_order_no_false_skip_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "sameline_order_observation")
    with
    | Ok _ -> failf "the refused bounded drive must fail the run"
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the bounded refusal is named"
          "the observation run for `bounded` did not execute" text;
        assert_no_receipt "sameline_order" "bounded" text []

(* The init auto-check tie reads the refusal's location: the bounded
   observation sharing the line is not a witness candidate and its span does
   not contain the refusal, so it takes no row. The unbounded declaration's
   span does contain the refusal, so its init skip row lands and the run
   proceeds. *)
let test_full_sameline_init_no_false_skip_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "sameline_init_observation")
    with
    | Error error ->
        failf "the unbounded init tie must take its skip row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        assert_no_receipt "sameline_init" "bounded" result.Lint.human
          (findings_of result);
        Alcotest.(check bool) "the unbounded declaration takes its row" true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.message = init_observation_receipt "unbounded")
             (findings_of result))

(* The span-interior tie accepts a refusal on the body's end line. *)
let test_full_span_edge_boundary_skip_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "law" ] }
        (fixture_path "span_end_boundary")
    with
    | Error error ->
        failf "the end-line boundary must take its row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let receipt = unbounded_receipt "law" in
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "QL004, QL010 and QL011 carry the row" 3
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info))
          rows

(* The span-interior tie accepts a refusal at the body's start position. *)
let test_full_span_start_boundary_skip_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "lawStart" ] }
        (fixture_path "span_start_boundary")
    with
    | Error error ->
        failf "the start-position boundary must take its row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let receipt = unbounded_receipt "lawStart" in
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "QL010 and QL011 carry the row" 2
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info))
          rows

(* The provenance walk is transitive through any number of import
   hops. The supplied invariant lives in the middle module; the unbounded
   law sits in the leaf. *)
let test_full_twohop_provenance_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "twohop_entry")
    with
    | Error error ->
        failf "the two-hop supplied invariant must take its rows: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let receipt = unbounded_receipt "supplied" in
        check_has_substring "the receipt is printed" receipt result.Lint.human;
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "QL010 and QL011 carry the row" 2
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info);
            Alcotest.(check bool) "a supplied-invariant drive carries the row"
              true
              (f.Finding.check = Finding.QL010
              || f.Finding.check = Finding.QL011))
          rows

(* The transitive walk follows a three-hop re-export chain. *)
let test_full_threehop_provenance_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "threehop_entry")
    with
    | Error error ->
        failf "the three-hop supplied invariant must take its rows: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let receipt = unbounded_receipt "supplied" in
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "QL010 and QL011 carry the row" 2
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info))
          rows

(* A qualified reference in a supplied declaration resolves
   through the declaring module's import binding. *)
let test_full_qualified_reference_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "qualified_ref_entry")
    with
    | Error error ->
        failf "the qualified reference must take its rows: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let receipt = unbounded_receipt "supplied" in
        check_has_substring "the receipt is printed" receipt result.Lint.human;
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "QL004, QL010 and QL011 carry the row" 3
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info);
            Alcotest.(check bool) "a driven check carries the row" true
              (f.Finding.check = Finding.QL004
              || f.Finding.check = Finding.QL010
              || f.Finding.check = Finding.QL011))
          rows

(* The unit-scope fallback resolves an entry-declared supplied
   val's unqualified imported name. Dropping the fallback loses every row. *)
let test_full_unit_scope_fallback_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "unit_scope_entry")
    with
    | Error error ->
        failf "the unit-scope fallback must take its rows: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let receipt = unbounded_receipt "supplied" in
        check_has_substring "the receipt is printed" receipt result.Lint.human;
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "QL004, QL010 and QL011 carry the row" 3
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info);
            Alcotest.(check bool) "a driven check carries the row" true
              (f.Finding.check = Finding.QL004
              || f.Finding.check = Finding.QL010
              || f.Finding.check = Finding.QL011))
          rows

(* A helper-of-helper in the imported module keeps the supplied row. *)
let test_full_helper_chain_provenance_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "helper_chain_entry")
    with
    | Error error ->
        failf "the helper chain must take its rows: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let receipt = unbounded_receipt "supplied" in
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "QL004, QL010 and QL011 carry the row" 3
          (List.length rows)

(* The path spelling of the entry does not change the skip-row decision:
   relative, dot-slash, absolute, dot-dot and symlinked spellings all keep
   the cross-file refusal's teeth. *)
let check_spelling_no_false_row label spec_path =
  match
    Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
      spec_path
  with
  | Ok _ -> failf "%s: the cross-file refusal must fail the run" label
  | Error error ->
      let text = Analysis.describe ~quint_path:"quint" error in
      check_has_substring (label ^ ": the refusal is named")
        "the observation run for `candidate` did not execute" text;
      Alcotest.(check bool) (label ^ ": no cross-file skip row") false
        (has_substring text "QNT501, candidate")

let test_full_path_spelling_no_false_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else begin
    let specs = Filename.concat (Sys.getcwd ()) "fixtures/specs" in
    check_spelling_no_false_row "relative"
      "fixtures/specs/crossfile_tie_entry.qnt";
    check_spelling_no_false_row "dot-slash"
      "./fixtures/specs/crossfile_tie_entry.qnt";
    check_spelling_no_false_row "absolute"
      (Filename.concat specs "crossfile_tie_entry.qnt");
    check_spelling_no_false_row "dot-dot"
      "fixtures/specs/../specs/crossfile_tie_entry.qnt";
    let link = Filename.temp_file "quint-audit-link-" ".dir" in
    Sys.remove link;
    Unix.symlink specs link;
    let aliased = Filename.concat link "crossfile_tie_entry.qnt" in
    check_spelling_no_false_row "symlink" aliased;
    Sys.remove link
  end

(* Mixed observation layers: an imported unbounded observation beside a
   bounded local one keeps the bounded failure; a local unbounded
   observation takes its row while an imported bounded sibling takes none.
   The obs/obsLaw pair in two_unbounded_observations pins the prefix-name edge. *)
let test_full_mixed_import_layers () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "mixed_import_entry")
    with
    | Ok _ -> failf "the mixed bounded observation must keep the failure"
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the bounded refusal is named"
          "the observation run for `bounded` did not execute" text;
        assert_no_receipt "mix" "bounded" text [];
        (match
           Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
             (fixture_path "mixed_local_entry")
         with
        | Error error ->
            failf "the local unbounded observation must take its row: %s"
              (Analysis.describe ~quint_path:"quint" error)
        | Ok result ->
            let findings = findings_of result in
            let has_msg name =
              List.exists
                (fun (f : Finding.finding) ->
                  f.Finding.message = unbounded_receipt name)
                findings
            in
            Alcotest.(check bool) "the unbounded observation has its row" true
              (has_msg "unbEntry");
            Alcotest.(check bool) "the imported bounded sibling has no row"
              false
              (has_msg "bLib"
              || List.exists
                   (fun (f : Finding.finding) ->
                     has_substring f.Finding.message "QNT501, bLib")
                   findings))

(* Quantifier shapes: nested, multi-line and page-spanning interiors all
   keep the declaration's skip row. *)
let check_quantifier_shape name =
  match
    Lint.run_full { Lint.quint = None; threshold = `Fail }
      { full_config with Lint.invariants = [ "law" ] }
      (fixture_path name)
  with
  | Error error ->
      failf "%s must take its row: %s" name
        (Analysis.describe ~quint_path:"quint" error)
  | Ok result ->
      let receipt = unbounded_receipt "law" in
      let rows =
        List.filter
          (fun (f : Finding.finding) -> f.Finding.message = receipt)
          (findings_of result)
      in
      Alcotest.(check bool) (name ^ ": QL010 carries the row") true
        (List.exists
           (fun (f : Finding.finding) -> f.Finding.check = Finding.QL010)
           rows);
      Alcotest.(check bool) (name ^ ": QL011 carries the row") true
        (List.exists
           (fun (f : Finding.finding) -> f.Finding.check = Finding.QL011)
           rows)

let test_full_quantifier_shape_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    List.iter check_quantifier_shape
      [ "quantifier_nested"; "quantifier_multiline";
        "quantifier_pages" ]

let test_full_violation () =
  with_full ~invariants:[ "small" ] "full_violation" (fun result ->
      Alcotest.(check int) "violation full exit 1" 1
        result.Lint.report.Report.exit_code;
      Alcotest.(check bool) "QL011 names the action" true
        (List.exists
           (fun f ->
             f.Finding.check = Finding.QL011
             && f.Finding.severity = Finding.Fail
             && has_substring f.Finding.message "advance")
           result.Lint.report.Report.findings);
      let doc = Report.json result.Lint.report in
      Alcotest.(check (option string)) "QL010 passes at init" (Some "pass")
        (status_of_check doc "QL010");
      Alcotest.(check (option string)) "QL011 fails" (Some "fail")
        (status_of_check doc "QL011"))

let test_full_init_false () =
  with_full ~invariants:[ "inRange" ] "full_init_false" (fun result ->
      Alcotest.(check int) "false init exits 1" 1
        result.Lint.report.Report.exit_code;
      Alcotest.(check bool) "QL007 fails on a false init" true
        (List.exists
           (fun f ->
             f.Finding.check = Finding.QL007
             && f.Finding.severity = Finding.Fail)
           result.Lint.report.Report.findings);
      let doc = Report.json result.Lint.report in
      Alcotest.(check (option string)) "QL010 does not claim a pass"
        (Some "warn") (status_of_check doc "QL010"))

let test_full_no_init_init_error () =
  with_full "full_no_init" (fun result ->
      Alcotest.(check int) "no-init full exits 1" 1
        result.Lint.report.Report.exit_code;
      let ql007 =
        List.filter
          (fun f ->
            f.Finding.check = Finding.QL007 && f.Finding.severity = Finding.Fail)
          result.Lint.report.Report.findings
      in
      Alcotest.(check int) "two QL007 fails (IR half + run half)" 2
        (List.length ql007);
      Alcotest.(check bool) "IR half names the missing init" true
        (List.exists
           (fun f ->
             has_substring f.Finding.message "module has no `init` action")
           ql007);
      Alcotest.(check bool) "run half carries the QNT404 detail" true
        (List.exists
           (fun f ->
             has_substring f.Finding.message "init raises an error"
             && has_substring f.Finding.message "QNT404")
           ql007);
      check_has_substring "report printed with the QL007 rows" "QL007"
        result.Lint.human;
      let doc = Report.json result.Lint.report in
      Alcotest.(check (option string)) "QL010 not evaluated" (Some "warn")
        (status_of_check doc "QL010");
      Alcotest.(check (option string)) "QL011 not evaluated" (Some "warn")
        (status_of_check doc "QL011"))

(* The CLI boundary is the contract surface: the test drives the built
   binary, never the library, so an exit-code regression dies here. A
   timeout is a genuine did-not-run. *)
let run_cli args =
  let out_path = Filename.temp_file "quint-audit-cli-out" ".txt" in
  let err_path = Filename.temp_file "quint-audit-cli-err" ".txt" in
  let out_fd =
    Unix.openfile out_path [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
  in
  let err_fd =
    Unix.openfile err_path [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
  in
  let argv = Array.of_list ("../bin/quint_audit_cli.exe" :: args) in
  let pid = Unix.create_process argv.(0) argv Unix.stdin out_fd err_fd in
  Unix.close out_fd;
  Unix.close err_fd;
  let _, status = Unix.waitpid [] pid in
  let code = match status with Unix.WEXITED n -> n | _ -> -1 in
  let out = read_file out_path and err = read_file err_path in
  Sys.remove out_path;
  Sys.remove err_path;
  (code, out, err)

let test_cli_full_did_not_run_exit_2 () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let code, _, err =
      run_cli
        [
          "full";
          fixture_path "full_clean";
          "--max-samples=5";
          "--max-steps=5";
          "--seed=0x2";
          "--run-timeout=0.001";
        ]
    in
    Alcotest.(check int) "CLI did-not-run exits 2" 2 code;
    check_has_substring "diagnostic names the init stage" "run: QL007 init:" err;
    check_has_substring "diagnostic is the timeout shape" "timed_out=true" err

(* The exit contract is one vocabulary: cmdliner's 123/124/125 defaults are
   mapped to 2, and every help page carries the README's cause list. *)
let test_cli_exit_contract () =
  let expect_code label expected args =
    let code, _, _ = run_cli args in
    Alcotest.(check int) label expected code
  in
  expect_code "--format=yaml exits 2" 2
    [ "lint"; "--format=yaml"; fixture_path "clean" ];
  expect_code "--fail-on=bogus exits 2" 2
    [ "lint"; "--fail-on=bogus"; fixture_path "clean" ];
  expect_code "--bogus exits 2" 2
    [ "lint"; "--bogus"; fixture_path "clean" ];
  expect_code "--max-samples=x exits 2" 2
    [ "lint"; "--max-samples=x"; fixture_path "clean" ];
  expect_code "no arguments exits 2" 2 [];
  let code, help, _ = run_cli [ "--help=plain" ] in
  Alcotest.(check int) "help exits 0" 0 code;
  List.iter
    (fun phrase -> check_has_substring ("help names: " ^ phrase) phrase help)
    [
      "on success.";
      "when findings meet the threshold.";
      "usage error";
      "missing quint";
      "non-ASCII input";
      "parse failure";
      "typed decode failure";
      "did not execute";
      "internal error";
    ];
  List.iter
    (fun code -> Alcotest.(check bool) ("help has no exit " ^ code) false
        (has_substring help code))
    [ "123"; "124"; "125" ];
  if quint_available () then begin
    expect_code "clean run exits 0" 0 [ "lint"; fixture_path "clean" ];
    expect_code "findings run exits 1" 1 [ "lint"; fixture_path "qp001_literal_false" ]
  end

(* The role split: an undeclared state-reading val is a witness (QL004)
   only; QL010/QL011 judge only the vals named by --invariant. Declaring
   the same val restores the invariant reading - with the real violation. *)
(* rundisc i_ql004_red_is_a_finding: a zero witness count is the check's
   red - a finding that exits 1, never a run error (exit 2). The fixture's
   witness val is true in no sampled trace. *)
let test_full_witness_dead_red () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    with_full "full_witness_dead" (fun result ->
        Alcotest.(check int) "a dead witness exits 1" 1
          result.Lint.report.Report.exit_code;
        Alcotest.(check bool) "the red is a QL004 fail" true
          (List.exists
             (fun f ->
               f.Finding.check = Finding.QL004
               && f.Finding.severity = Finding.Fail
               && has_substring f.Finding.message "was reached in 0 of")
             result.Lint.report.Report.findings))

let test_full_witness_invariant_roles () =
  if not (quint_available ()) then Alcotest.skip ()
  else begin    with_full "full_witness_initonly" (fun result ->
        Alcotest.(check int) "undeclared witness exits 0" 0
          result.Lint.report.Report.exit_code;
        Alcotest.(check bool) "no QL011 fail on an undeclared witness" false
          (List.exists
             (fun f ->
               f.Finding.check = Finding.QL011
               && f.Finding.severity = Finding.Fail)
             result.Lint.report.Report.findings);
        let doc = Report.json result.Lint.report in
        Alcotest.(check (option string)) "QL011 not evaluated" (Some "warn")
          (status_of_check doc "QL011");
        Alcotest.(check (option string)) "QL004 witness ran" (Some "pass")
          (status_of_check doc "QL004"));
    with_full ~invariants:[ "initOnly" ] "full_witness_initonly"
      (fun result ->
        Alcotest.(check int) "declared invariant exits 1" 1
          result.Lint.report.Report.exit_code;
        Alcotest.(check bool) "declared violation names the action" true
          (List.exists
             (fun f ->
               f.Finding.check = Finding.QL011
               && f.Finding.severity = Finding.Fail
               && has_substring f.Finding.message "advance")
             result.Lint.report.Report.findings))
  end

(* the 0.34 auto-check attribution is unconditional on witness
   candidates. A false declared invariant in a module with no candidate is a
   named QL010 fail, and the not-evaluated note never shares the report with
   it. *)
let test_full_auto_inv_no_witness () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "full_auto_inv_no_witness" (fun result ->
        let findings = result.Lint.report.Report.findings in
        Alcotest.(check bool) "QL010 names the violated invariant" true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL010
               && f.Finding.severity = Finding.Fail
               && has_substring f.Finding.message "`bad`")
             findings);
        Alcotest.(check bool) "the not-evaluated note is absent" false
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL010
               && has_substring f.Finding.message "was not evaluated")
             findings);
        let doc = Report.json result.Lint.report in
        Alcotest.(check (option string)) "the QL010 row is a fail" (Some "fail")
          (status_of_check doc "QL010"))

(* one declaration, one verdict row. The auto-check failure and the
   "not evaluated" note never coexist for the same report, and the
   observation drive's attribution does not add a second row. *)
let test_full_auto_inv_single_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "full_auto_inv_observed" (fun result ->
        let ql010 =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.check = Finding.QL010)
            result.Lint.report.Report.findings
        in
        Alcotest.(check int) "exactly one QL010 finding" 1
          (List.length ql010);
        Alcotest.(check bool) "it names the violated invariant" true
          (has_substring (List.hd ql010).Finding.message "`bad`");
        Alcotest.(check bool) "the not-evaluated note is absent" false
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL010
               && has_substring f.Finding.message "was not evaluated")
             ql010);
        Alcotest.(check int) "the named failure exits 1" 1
          result.Lint.report.Report.exit_code)

(* an imported invariant that fails is attributed to the audited unit,
   naming the module it came from - the false "main-module invariant" scope is
   gone. *)
let test_full_auto_inv_imported_fail () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "full_auto_inv_imported_fail" (fun result ->
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "FullImportedFail")
            result.Lint.report.Report.findings
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length rows);
        let row = List.hd rows in
        Alcotest.(check bool) "the row is a fail" true
          (row.Finding.severity = Finding.Fail);
        Alcotest.(check bool) "it names the invariant and its declaring module"
          true
          (has_substring row.Finding.message
             "`libbad` (imported from FullImportedLibFail)");
        Alcotest.(check bool) "the false main-module scope is gone" false
          (has_substring row.Finding.message "main-module");
        let doc = Report.json result.Lint.report in
        Alcotest.(check (option string)) "the entry module's QL010 row is a fail"
          (Some "fail")
          (status_of_check_in doc "QL010" "FullImportedFail"))

(* an imported-only invariant the auto-check evaluated and passed is a
   pass naming it - never the not-evaluated note. The info severity is what
   keeps the row out of a `--fail-on=warn` red. *)
let test_full_auto_inv_imported_only_pass () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "full_auto_inv_imported_ok" (fun result ->
        let findings = result.Lint.report.Report.findings in
        let entry_rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "FullImportedOk")
            findings
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length entry_rows);
        let row = List.hd entry_rows in
        Alcotest.(check bool) "the not-evaluated note is absent" false
          (has_substring row.Finding.message "was not evaluated");
        Alcotest.(check bool) "the row is an info, never a warn" true
          (row.Finding.severity = Finding.Info);
        Alcotest.(check bool) "the pass names the evaluated invariant" true
          (has_substring row.Finding.message
             "invariant `libok` (imported from FullImportedLibOk) holds at the \
              initial state");
        let doc = Report.json result.Lint.report in
        Alcotest.(check (option string))
          "the entry module's QL010 row is a pass" (Some "pass")
          (status_of_check_in doc "QL010" "FullImportedOk"))

(* a supplied --invariant name resolves over the audited unit, the same
   program scope as the 0.34 auto-check. A multi-module spec whose supplied
   name declares an invariant in an imported module is evaluated and
   reported - naming the declaring module - never the module-local exit 2. *)
let test_full_supplied_inv_imported () =
  with_full ~invariants:[ "libbad" ] "supplied_inv_imported_fail" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "SuppliedInvFail")
          result.Lint.report.Report.findings
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is a fail" true
        (row.Finding.severity = Finding.Fail);
      Alcotest.(check bool) "it names the invariant and its declaring module"
        true
        (has_substring row.Finding.message
           "`libbad` (imported from SuppliedInvLibFail)");
      Alcotest.(check int) "the named failure exits 1, never 2" 1
        result.Lint.report.Report.exit_code)

(* refusal wording: a supplied name that resolves nowhere names no
   invariant of the audited unit - the audited unit is the searched surface,
   not the entry module alone. *)
let test_full_supplied_inv_unresolved () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "nosuchinv" ] }
        (fixture_path "full_clean")
    with
    | Ok _ -> failf "an unresolvable supplied name must be refused"
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        Alcotest.(check bool) "the refusal names the audited unit" true
          (has_substring text "names no invariant of the audited unit")

(* an imported-only set a SUPPLIED name evaluates and passes
   is reported the same way the auto-check pass is - a pass naming what was
   evaluated. Before the fix a supplied name suppressed the row and the report
   showed a bare pass naming nothing. *)
let test_full_supplied_inv_imported_pass () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full ~invariants:[ "libok" ] "supplied_inv_imported_ok" (fun result ->
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "SuppliedInvOk")
            result.Lint.report.Report.findings
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length rows);
        let row = List.hd rows in
        Alcotest.(check bool) "the row is an info, never a warn" true
          (row.Finding.severity = Finding.Info);
        Alcotest.(check bool) "the pass names the evaluated invariant" true
          (has_substring row.Finding.message
             "invariant `libok` (imported from SuppliedInvLibOk) holds at the \
              initial state");
        let doc = Report.json result.Lint.report in
        Alcotest.(check (option string))
          "the entry module's QL010 row is a pass" (Some "pass")
          (status_of_check_in doc "QL010" "SuppliedInvOk"))

(* The same symmetry when the supplied name is the ONLY evaluator: quint's
   auto-check checks declared `invariant`s, so an imported nullary `val` is
   evaluated by the supplied drive alone. The row names it and does not claim
   the auto-check evaluated it. Runs under both quint pins. *)
let test_full_supplied_inv_val_pass () =
  with_full ~invariants:[ "libval" ] "supplied_inv_val_ok" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "SuppliedInvValOk")
          result.Lint.report.Report.findings
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is an info, never a warn" true
        (row.Finding.severity = Finding.Info);
      Alcotest.(check bool) "the pass names the evaluated declaration" true
        (has_substring row.Finding.message
           "invariant `libval` (imported from SuppliedInvValLib) holds at the \
            initial state");
      Alcotest.(check bool) "the supplied drive is not reported as the auto-check"
        false (has_substring row.Finding.message "auto-checked"))

(* a library module with no `init` action cannot host a supplied
   name, so resolution skips it instead of failing the whole audit. The entry
   module still evaluates the name and reports its violation. Before the fix
   the library's unit failed to resolve it and the report was suppressed with
   exit 2. *)
let test_full_supplied_lib_without_init () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full ~invariants:[ "safety" ] "supplied_lib_no_init" (fun result ->
        Alcotest.(check int) "the violation exits 1, never 2" 1
          result.Lint.report.Report.exit_code;
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "SuppliedLibNoInit")
            result.Lint.report.Report.findings
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length rows);
        let row = List.hd rows in
        Alcotest.(check bool) "the row is a fail" true
          (row.Finding.severity = Finding.Fail);
        check_has_substring "the row names the local declaration"
          "invariant `safety` is false at the initial state"
          row.Finding.message;
        Alcotest.(check bool) "no imported attribution" false
          (has_substring row.Finding.message "imported from"))

(* a drivable sibling whose unit lacks the
   supplied name does not veto the run. The audit drives the module whose unit
   provides the name (per-unit drive, per-unit report); the sibling reports,
   about its own unit, that no supplied name resolves there. Before the fix the
   sibling's resolution refusal suppressed the whole audit with exit 2 and no
   report. The quint oracle decides the drive question: the declaring module's
   drive executes, the sibling's drive refuses (QNT404, name not found) - the
   sibling's only relationship to the name is not having it. Runs under both
   quint pins. *)
let test_full_supplied_drivable_sibling_lacks () =
  with_full ~invariants:[ "safety" ] "supplied_sibling_lacks" (fun result ->
      Alcotest.(check int) "the run is not vetoed: exits 1" 1
        result.Lint.report.Report.exit_code;
      let rows module_name =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = module_name)
          result.Lint.report.Report.findings
      in
      let driver_rows = rows "SuppliedSiblingLacks" in
      Alcotest.(check int) "one QL010 row on the declaring module" 1
        (List.length driver_rows);
      let driver_row = List.hd driver_rows in
      Alcotest.(check bool) "the declaring module's row is a fail" true
        (driver_row.Finding.severity = Finding.Fail);
      check_has_substring "the declaring module evaluates its own declaration"
        "invariant `safety` is false at the initial state"
        driver_row.Finding.message;
      let sibling_rows = rows "SuppliedSiblingLacksLib" in
      Alcotest.(check int) "one QL010 row on the sibling" 1
        (List.length sibling_rows);
      let sibling_row = List.hd sibling_rows in
      Alcotest.(check bool) "the sibling's row is the not-evaluated note" true
        (sibling_row.Finding.severity = Finding.Warn);
      check_has_substring
        "the sibling states its own unit hosted no supplied name"
        "no supplied `--invariant` name resolves in the audited unit's scope"
        sibling_row.Finding.message;
      Alcotest.(check bool) "the refusal wording is gone" false
        (has_substring result.Lint.human
           "names no invariant of the audited unit"))

(* The multi-unit rule, pinned in a file where TWO drivable units declare the
   supplied name: per-unit drive, per-unit report - each unit evaluates its
   own declaration. A local pass reports no row (the plain-pass rule), a local
   fail names its declaration; no unit answers for the other. Runs under both
   quint pins. *)
let test_full_supplied_two_declaring () =
  with_full ~invariants:[ "safety" ] "supplied_two_declaring" (fun result ->
      Alcotest.(check int) "the local failure exits 1" 1
        result.Lint.report.Report.exit_code;
      let rows module_name =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = module_name)
          result.Lint.report.Report.findings
      in
      Alcotest.(check int)
        "the passing local declaration reports no row (plain pass)" 0
        (List.length (rows "SuppliedTwoDeclaringA"));
      let fail_rows = rows "SuppliedTwoDeclaringB" in
      Alcotest.(check int) "one QL010 row on the failing unit" 1
        (List.length fail_rows);
      let fail_row = List.hd fail_rows in
      Alcotest.(check bool) "the failing unit's row is a fail" true
        (fail_row.Finding.severity = Finding.Fail);
      check_has_substring "the failing unit evaluates its own declaration"
        "invariant `safety` is false at the initial state"
        fail_row.Finding.message;
      Alcotest.(check bool) "no cross-unit attribution" false
        (has_substring fail_row.Finding.message "imported from"))

let report_dedup_removed doc =
  let dedup = json_field "dedup" doc in
  match json_field "removed" dedup with
  | `Int n -> n
  | _ -> failf "dedup.removed is not an integer"

(* a module's QL010 verdict is what that module's own
   drive observed, never a pass produced by collapsing a finding another module
   emitted too. Two audited modules import the same library and each drives the
   same failing imported declaration, so the two findings agree on every dedup
   key field. The report-wide dedup still collapses the row in the flat findings
   list - the schema's own key - and both modules' rows fail. Before the fix the
   losing module's row read `pass` while quint reported the violation for it.
   Runs under both quint pins. *)
let test_full_shared_import_both_fail () =
  with_full ~invariants:[ "bad" ] "shared_import_fail" (fun result ->
      Alcotest.(check int) "each unit's violation exits 1" 1
        result.Lint.report.Report.exit_code;
      let doc = Report.json result.Lint.report in
      List.iter
        (fun module_name ->
          Alcotest.(check (option string))
            (module_name ^ " reports its own failure")
            (Some "fail")
            (status_of_check_in doc "QL010" module_name))
        [ "SharedImportFailA"; "SharedImportFailB" ];
      Alcotest.(check int) "the identical rows still collapse in the flat list"
        1 (report_dedup_removed doc);
      let flat =
        List.filter
          (fun (f : Finding.finding) -> f.Finding.check = Finding.QL010)
          result.Lint.report.Report.findings
      in
      Alcotest.(check bool) "the flat list keeps one row for the shared failure"
        true
        (List.exists
           (fun (f : Finding.finding) ->
             f.Finding.module_name = "SharedImportFailA"
             || f.Finding.module_name = "SharedImportFailB")
           flat))

(* The 0.34 auto-check shape of the same defect: two units each drive their own
   `init`, quint checks the same imported invariant in both, and the two
   violations are identical. Both rows fail; the flat list keeps one row. *)
let test_full_shared_import_auto_both_fail () =
  if not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "shared_import_auto_fail" (fun result ->
        Alcotest.(check int) "the auto-checked violations exit 1" 1
          result.Lint.report.Report.exit_code;
        let doc = Report.json result.Lint.report in
        List.iter
          (fun module_name ->
            Alcotest.(check (option string))
              (module_name ^ " reports its own failure")
              (Some "fail")
              (status_of_check_in doc "QL010" module_name))
          [ "SharedImportAutoFailA"; "SharedImportAutoFailB" ];
        Alcotest.(check int)
          "the identical rows still collapse in the flat list" 1
          (report_dedup_removed doc))

(* The adjacent shape: two units import libraries that declare the same name and
   only one unit's declaration fails. Their findings never share a dedup key, so
   the verdicts are pass and fail - the guard against answering a duplicate with
   duplicate suppression. Runs under both quint pins. *)
let test_full_shared_import_one_fail () =
  with_full ~invariants:[ "bad" ] "shared_import_one_fail" (fun result ->
      let doc = Report.json result.Lint.report in
      Alcotest.(check (option string)) "the failing unit reports a fail"
        (Some "fail")
        (status_of_check_in doc "QL010" "SharedImportOneFailA");
      Alcotest.(check (option string)) "the passing unit reports a pass"
        (Some "pass")
        (status_of_check_in doc "QL010" "SharedImportOneFailB");
      Alcotest.(check int) "nothing collapses when the rows differ" 0
        (report_dedup_removed doc))

(* The same shape with a nullary `val`, so the cell runs under both pins. *)
let test_full_supplied_lib_without_init_val () =
  with_full ~invariants:[ "safety" ] "supplied_lib_no_init_val" (fun result ->
      Alcotest.(check int) "the violation exits 1, never 2" 1
        result.Lint.report.Report.exit_code;
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "SuppliedLibNoInitVal")
          result.Lint.report.Report.findings
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is a fail" true
        (row.Finding.severity = Finding.Fail);
      check_has_substring "the row names the local declaration"
        "invariant `safety` is false at the initial state" row.Finding.message;
      Alcotest.(check bool) "no imported attribution" false
        (has_substring row.Finding.message "imported from"))

(* the library module declares a nullary `val init` - a declaration
   quint's own drive refuses (QNT501). Hostability requires an `init` ACTION,
   so the library cannot host a supplied name and resolution skips it; the
   entry module evaluates the supplied name and reports its violation. Before
   the fix the library read as hostable on the name alone and the audit died
   with a usage error (`names no invariant of the audited unit`) that is
   false for the entry that declares the name. The import is qualified: the
   wildcard form puts the val in the entry's own namespace, where quint
   refuses the whole file at parse (measured on both pins). *)
let test_full_supplied_lib_val_init () =
  with_full ~invariants:[ "safety" ] "supplied_lib_val_init" (fun result ->
      Alcotest.(check int) "the violation exits 1, never the old exit 2" 1
        result.Lint.report.Report.exit_code;
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "SuppliedLibValInit")
          result.Lint.report.Report.findings
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is a fail" true
        (row.Finding.severity = Finding.Fail);
      check_has_substring "the row names the local declaration"
        "invariant `safety` is false at the initial state" row.Finding.message;
      let lib_rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL007
            && f.Finding.module_name = "SuppliedLibValInitLib"
            && f.Finding.severity = Finding.Fail)
          result.Lint.report.Report.findings
      in
      Alcotest.(check bool) "the library's refused val init is surfaced" true
        (List.exists
           (fun (f : Finding.finding) ->
             has_substring f.Finding.message "QNT501")
           lib_rows))

(* hostability is the audited unit's property. An entry whose `init`
   is unqualified-imported from a sibling file is drivable, so supplied-name
   resolution evaluates the name. The row names the imported declaration; the
   module never takes the note that claims no name was supplied. *)
let test_full_supplied_unit_imported_init () =
  with_full ~invariants:[ "safety" ] "unit_init_entry" (fun result ->
      Alcotest.(check int) "the violation exits 1, never 2" 1
        result.Lint.report.Report.exit_code;
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "UnitInitEntry")
          result.Lint.report.Report.findings
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is a fail" true
        (row.Finding.severity = Finding.Fail);
      check_has_substring "the row names the imported declaration"
        "invariant `safety` (imported from UnitInitLib) is false at the initial \
         state"
        row.Finding.message;
      Alcotest.(check bool) "the entry never claims no name was supplied" false
        (has_substring row.Finding.message
           "no `--invariant` declaration was supplied"))

(* the search stops at the direct unqualified imports.
   quint does not re-export an import, so an `init` two hops away cannot drive
   the entry; the entry states that its init established no state and never
   evaluates the name. The middle module, one hop from the leaf, is hostable
   and evaluates the imported declaration. *)
let test_full_supplied_two_hop_init_not_hostable () =
  with_full ~invariants:[ "deepok" ] "unit_two_hop_entry" (fun result ->
      Alcotest.(check int) "the file exits 1" 1
        result.Lint.report.Report.exit_code;
      let rows module_name =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = module_name)
          result.Lint.report.Report.findings
      in
      let entry_rows = rows "UnitTwoHopEntry" in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length entry_rows);
      let entry_row = List.hd entry_rows in
      check_has_substring "the entry states its init established no state"
        "init did not establish a state" entry_row.Finding.message;
      Alcotest.(check bool) "the entry never evaluates the two-hop name" false
        (has_substring entry_row.Finding.message "deepok");
      let mid_rows = rows "UnitTwoHopMid" in
      Alcotest.(check int) "one QL010 row on the middle module" 1
        (List.length mid_rows);
      check_has_substring "the middle module evaluates the imported name"
        "invariant `deepok` (imported from UnitTwoHopLeaf) is false at the \
         initial state"
        (List.hd mid_rows).Finding.message)

(* A qualified import confers no hostability: its declarations stay outside
   the unit. The entry has no init to drive, so the
   supplied name is not evaluated there and the init error stays loud. *)
let test_full_supplied_qualified_init_not_hostable () =
  with_full ~invariants:[ "shared" ] "unit_qual_init_entry" (fun result ->
      Alcotest.(check int) "the file exits 1" 1
        result.Lint.report.Report.exit_code;
      let findings = result.Lint.report.Report.findings in
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "UnitQualInitEntry")
          findings
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      check_has_substring "the entry states its init established no state"
        "init did not establish a state" row.Finding.message;
      Alcotest.(check bool) "the entry never evaluates the qualified name"
        false (has_substring row.Finding.message "shared");
      Alcotest.(check bool) "the init error is loud" true
        (List.exists
           (fun (f : Finding.finding) ->
             f.Finding.check = Finding.QL007
             && f.Finding.module_name = "UnitQualInitEntry"
             && has_substring f.Finding.message "init raises an error")
           findings))

(* a local `init` keeps the entry hostable, and a
   same-named declaration that is unqualified elsewhere in the file (the
   sibling's unit carries it through its own import) never answers for the
   entry. The sibling reports the name as an imported pass. *)
let test_full_supplied_shadow_local_init () =
  with_full ~invariants:[ "safety" ] "unit_shadow_local" (fun result ->
      Alcotest.(check int) "the entry violation exits 1" 1
        result.Lint.report.Report.exit_code;
      let findings = result.Lint.report.Report.findings in
      let rows module_name =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = module_name)
          findings
      in
      let entry_rows = rows "UnitShadowEntry" in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length entry_rows);
      let entry_row = List.hd entry_rows in
      Alcotest.(check bool) "the entry's row is a fail" true
        (entry_row.Finding.severity = Finding.Fail);
      check_has_substring "the entry's own declaration is the subject"
        "invariant `safety` is false at the initial state"
        entry_row.Finding.message;
      Alcotest.(check bool) "the sibling is never the attribution" false
        (has_substring entry_row.Finding.message "imported from");
      let sibling_rows = rows "UnitShadowSibling" in
      Alcotest.(check int) "one QL010 row on the sibling" 1
        (List.length sibling_rows);
      check_has_substring "the sibling reports the imported pass"
        "invariant `safety` (imported from UnitShadowLib) holds at the initial \
         state"
        (List.hd sibling_rows).Finding.message)

(* The leniency's boundary: a drivable sibling declares the same name. The
   entry's supplied resolution stays module-local, so the entry's own
   declaration is evaluated and the sibling's passing one never answers for
   it. *)
let test_full_supplied_shadow_hostability () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full ~invariants:[ "safety" ] "supplied_shadow_hostability"
      (fun result ->
        Alcotest.(check int) "the entry violation exits 1" 1
          result.Lint.report.Report.exit_code;
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "SuppliedShadowHost")
            result.Lint.report.Report.findings
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length rows);
        let row = List.hd rows in
        Alcotest.(check bool) "the row is a fail" true
          (row.Finding.severity = Finding.Fail);
        check_has_substring "the entry's own declaration is the subject"
          "invariant `safety` is false at the initial state"
          row.Finding.message;
        Alcotest.(check bool) "the sibling is never the attribution" false
          (has_substring row.Finding.message "imported from");
        let doc = Report.json result.Lint.report in
        Alcotest.(check (option string)) "the sibling passes on its own"
          (Some "pass")
          (status_of_check_in doc "QL010" "SuppliedShadowHostLib"))

(* the wildcard instance import (`import M(c = 1).*`) reaches the
   library's names without a prefix, so its declarations are in the audited
   unit. A supplied name declared there is evaluated and its violation is
   reported with the declaring module, never the usage error that claims the
   name is outside the unit. *)
let test_full_instance_wild_supplied () =
  with_full ~invariants:[ "cap" ] "instance_wild_supplied" (fun result ->
      Alcotest.(check int) "the violation exits 1, never 2" 1
        result.Lint.report.Report.exit_code;
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "InstanceWildEntry")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is a fail" true
        (row.Finding.severity = Finding.Fail);
      check_has_substring "the row names the instance-imported declaration"
        "invariant `cap` (imported from InstanceWildLib) is false at the \
         initial state" row.Finding.message)

(* the entry declares no `init`, and
   the run it drives arrives through the wildcard instance import. The unit is
   hostable, so the supplied name is evaluated and named as a pass. Before the
   fix the entry was skipped and reported that no name had been supplied. *)
let test_full_instance_wild_init () =
  with_full ~invariants:[ "cap" ] "instance_wild_init" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "InstanceWildInitEntry")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is an info pass" true
        (row.Finding.severity = Finding.Info);
      check_has_substring "the pass names the instance-imported declaration"
        "invariant `cap` (imported from InstanceWildInitLib) holds at the \
         initial state" row.Finding.message;
      Alcotest.(check bool) "the entry never claims no name was supplied" false
        (has_substring row.Finding.message
           "no `--invariant` declaration was supplied"))

(* the auto-check pass row names the
   instance-imported module. Before the fix the same row reported that the
   declaring module was not resolved. *)
let test_full_instance_wild_auto_attribution () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "instance_wild_inv_auto" (fun result ->
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "InstanceWildInvEntry")
            (findings_of result)
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length rows);
        let row = List.hd rows in
        Alcotest.(check bool) "the row is an info pass" true
          (row.Finding.severity = Finding.Info);
        check_has_substring "the pass names the instance-imported module"
          "invariant `cap` (imported from InstanceWildInvLib) holds at the \
           initial state (auto-checked by quint 0.34)"
          row.Finding.message;
        Alcotest.(check bool) "the attribution is resolved" false
          (has_substring row.Finding.message "declaring module not resolved");
        Alcotest.(check bool) "the unit census sees the declaration" false
          (has_substring row.Finding.message "was not evaluated"))

(* The exclusion side of the import-form matrix: an aliased import and an
   aliased instance import reach their declarations only through the alias
   prefix, so a supplied name they declare stays outside the audited unit and
   the resolution refuses it. *)
let test_full_import_alias_excluded () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "shared" ] }
        (fixture_path "import_alias_excluded")
    with
    | Ok _ -> failf "an alias-only declaration must stay outside the unit"
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        Alcotest.(check bool) "the refusal names the audited unit" true
          (has_substring text "names no invariant of the audited unit")

(* a re-export (`export Lib.*` in a module the entry imports
   unqualified) reaches the library's names without a prefix, so its
   declarations are in the audited unit. A supplied name declared there is
   evaluated and its violation is reported with the declaring module, never
   the usage error that claims the name is outside the unit. *)
let test_full_export_reexport_supplied () =
  with_full ~invariants:[ "cap" ] "export_wild_supplied" (fun result ->
      Alcotest.(check int) "the violation exits 1, never 2" 1
        result.Lint.report.Report.exit_code;
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "ExportWildEntry")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is a fail" true
        (row.Finding.severity = Finding.Fail);
      check_has_substring "the row names the re-exported declaration"
        "invariant `cap` (imported from ExportWildLib) is false at the \
         initial state" row.Finding.message)

(* the entry declares no `init`, and
   the run it drives arrives through the re-export. The unit is hostable, so
   the supplied name is evaluated and named as a pass. Before the fix the
   entry was skipped and reported that no name had been supplied. *)
let test_full_export_reexport_init () =
  with_full ~invariants:[ "cap" ] "export_init_hosted" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "ExportInitEntry")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is an info pass" true
        (row.Finding.severity = Finding.Info);
      check_has_substring "the pass names the re-exported declaration"
        "invariant `cap` (imported from ExportInitLib) holds at the initial \
         state" row.Finding.message;
      Alcotest.(check bool) "the entry never claims no name was supplied" false
        (has_substring row.Finding.message
           "no `--invariant` declaration was supplied"))

(* the auto-check pass row names the
   module the re-export reaches. Before the fix the same row reported that the
   declaring module was not resolved. *)
let test_full_export_auto_attribution () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "export_inv_auto" (fun result ->
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "ExportInvEntry")
            (findings_of result)
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length rows);
        let row = List.hd rows in
        Alcotest.(check bool) "the row is an info pass" true
          (row.Finding.severity = Finding.Info);
        check_has_substring "the pass names the re-exported module"
          "invariant `cap` (imported from ExportInvLib) holds at the initial \
           state (auto-checked by quint 0.34)"
          row.Finding.message;
        Alcotest.(check bool) "the attribution is resolved" false
          (has_substring row.Finding.message "declaring module not resolved");
        Alcotest.(check bool) "the unit census sees the declaration" false
          (has_substring row.Finding.message "was not evaluated"))

(* quint resolves a re-export chain, so the
   audited unit follows it and a supplied name declared at the leaf is
   evaluated and named. Before the fix the entry claimed no name was
   supplied. *)
let test_full_export_chain_supplied () =
  with_full ~invariants:[ "cap" ] "export_chain3" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "ExportChainEntry")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is an info pass" true
        (row.Finding.severity = Finding.Info);
      check_has_substring "the pass names the leaf module"
        "invariant `cap` (imported from ExportChainBaz) holds at the initial \
         state" row.Finding.message;
      Alcotest.(check bool) "the entry never claims no name was supplied" false
        (has_substring row.Finding.message
           "no `--invariant` declaration was supplied"))

(* an export written against a qualified
   alias (`import Lib as Q` and `export Q.*`) reaches the library's names
   without a prefix, so the aliased module joins the unit even though a
   direct qualified import on its own confers nothing. *)
let test_full_export_alias_supplied () =
  with_full ~invariants:[ "cap" ] "export_alias_qualified" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "ExportAliasEntry")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is an info pass" true
        (row.Finding.severity = Finding.Info);
      check_has_substring "the pass names the aliased module"
        "invariant `cap` (imported from ExportAliasLib) holds at the initial \
         state" row.Finding.message;
      Alcotest.(check bool) "the entry never claims no name was supplied" false
        (has_substring row.Finding.message
           "no `--invariant` declaration was supplied"))

(* the collision between a top-level module named Q and the alias Q of
   `import Lib as Q`. quint resolves the export's Q through the module-local
   alias, so the audit follows the alias and never the same-named top-level
   module. Before the fix the unit lost the library, the supplied name silently
   became the false no-name note, and the aliased module appeared in no row. *)
let test_full_export_alias_shadow_supplied () =
  with_full ~invariants:[ "cap" ] "export_alias_shadow" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "ExportShadowEntry")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is an info pass" true
        (row.Finding.severity = Finding.Info);
      check_has_substring "the pass names the aliased module"
        "invariant `cap` (imported from ExportShadowLib) holds at the initial \
         state" row.Finding.message;
      Alcotest.(check bool) "the entry never claims no name was supplied" false
        (has_substring row.Finding.message
           "no `--invariant` declaration was supplied");
      Alcotest.(check bool) "the top-level collision module never answers" false
        (has_substring row.Finding.message "imported from Q"))

(* the same collision without a re-export. quint does not
   resolve the module-local alias at the entry, so neither the alias's module
   nor the top-level Q joins the unit. A unit that gained either would report a
   supplied-name reading for the entry; the contracted hostability skip stands. *)
let test_full_export_alias_shadow_nonexport () =
  with_full ~invariants:[ "cap" ] "export_alias_shadow_nonexport" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "ExportShadowEntry")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is the hostability skip" true
        (row.Finding.severity = Finding.Warn);
      Alcotest.(check bool) "the entry reports no supplied-name reading" false
        (has_substring row.Finding.message "invariant `cap`");
      Alcotest.(check bool) "the aliased module never answers for the entry"
        false
        (has_substring row.Finding.message
           "invariant `cap` (imported from ExportShadowLib)");
      Alcotest.(check bool) "the top-level collision module never answers" false
        (has_substring row.Finding.message "invariant `cap` (imported from Q)"))

(* a NAMED re-export beside an unre-exported sibling. The named
   admission is name-granular, so the sibling stays outside the unit while the
   re-exported name still joins it: the supplied name is evaluated and named
   with its declaring module. *)
let test_full_export_named_supplied () =
  with_full ~invariants:[ "okname" ] "export_named_subset" (fun result ->
      let rows =
       List.filter
         (fun (f : Finding.finding) ->
           f.Finding.check = Finding.QL010
           && f.Finding.module_name = "ExportNamedEntry")
         (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
       (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is an info pass" true
       (row.Finding.severity = Finding.Info);
      check_has_substring "the pass names the declaring module"
       "invariant `okname` (imported from ExportNamedLib) holds at the initial \
        state" row.Finding.message;
      Alcotest.(check bool) "the sibling never answers" false
       (has_substring row.Finding.message "`cap`"))

(* the named export's only evaluable declaration is the one it
   names, so the name-granular admission and quint's own resolution agree. *)
let test_full_export_named_only () =
  with_full ~invariants:[ "okname" ] "export_named_resolvable" (fun result ->
      let rows =
       List.filter
         (fun (f : Finding.finding) ->
           f.Finding.check = Finding.QL010
           && f.Finding.module_name = "ExportNamedOkEntry")
         (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
       (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is an info pass" true
       (row.Finding.severity = Finding.Info);
      check_has_substring "the pass names the declaring module"
       "invariant `okname` (imported from ExportNamedOkLib) holds at the \
        initial state" row.Finding.message)

(* The wildcard route: a wildcard re-export provides the names the
   module it names provides, and a named hop beneath it provides one name. The
   chain still resolves the name it does provide at the entry. *)
let test_full_export_wild_indirect_supplied () =
  with_full ~invariants:[ "okname" ] "export_wild_indirect" (fun result ->
      let rows =
       List.filter
         (fun (f : Finding.finding) ->
           f.Finding.check = Finding.QL010
           && f.Finding.module_name = "ExportWildIndirectEntry")
         (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
       (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the row is an info pass" true
       (row.Finding.severity = Finding.Info);
      check_has_substring "the pass names the declaring module"
       "invariant `okname` (imported from ExportWildIndirectLib) holds at the \
        initial state" row.Finding.message)

(* the census counts `invariant` declarations, so a unit of nullary
   vals takes the not-evaluated row. Each val is evaluable when a supplied name
   asks for it, which is the separate reading the row does not describe. *)
let test_full_note_val_only_unit () =
  with_full "note_val_only_unit" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "NoteValOnly")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the census row is a warn" true
        (row.Finding.severity = Finding.Warn);
      check_has_substring "the census wording is quoted"
        "no `--invariant` declaration was supplied" row.Finding.message)

(* the same unit evaluates a nullary val when the name
   is supplied, so the note's claim is about the auto-check census only. *)
let test_full_val_only_unit_supplied () =
  with_full ~invariants:[ "va" ] "note_val_only_unit" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = "NoteValOnly")
          (findings_of result)
      in
      Alcotest.(check int) "one QL010 row on the entry module" 1
        (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the supplied reading is an info pass" true
        (row.Finding.severity = Finding.Info);
      check_has_substring "the pass names the supplied val"
        "invariant `va` (imported from NoteValLibA) holds at the initial state"
        row.Finding.message)

(* a parse-only declaration outside the audited unit stops the init
   run, so the entry takes the run wording of the not-evaluated row while QL007
   carries the typecheck error. QP005 rows are the audited module's own
   declarations, so none of them discloses the failure. *)
let test_full_note_out_of_unit_parseonly () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "note_parseonly_sibling" (fun result ->
        let findings = findings_of result in
        let entry_rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "NoteParseonlyEntry")
            findings
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length entry_rows);
        let row = List.hd entry_rows in
        Alcotest.(check bool) "the run row is a warn" true
          (row.Finding.severity = Finding.Warn);
        check_has_substring "the run wording is quoted"
          "init did not establish a state" row.Finding.message;
        Alcotest.(check bool) "the entry's init error is loud" true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL007
               && f.Finding.module_name = "NoteParseonlyEntry"
               && has_substring f.Finding.message "QNT000")
             findings);
        Alcotest.(check bool)
          "no QP005 row of the entry discloses the declaration" false
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QP005
               && f.Finding.module_name = "NoteParseonlyEntry"
               && has_substring f.Finding.message "`pi`")
             findings))

(* no module in the file has an `init` to drive, so no supplied name
   can be evaluated: resolution fails with the contracted usage error rather
   than skipping every module silently. See the invariant_usage_error block
   below, where the helper is defined. *)

(* the pass row names a module the entry imports. An
   unrelated module declaring the same name is never the attribution, whatever
   program order puts first. *)
let test_full_shadow_attrib_pass () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "shadow_attrib_pass" (fun result ->
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "ShadowAttribPass")
            result.Lint.report.Report.findings
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length rows);
        let row = List.hd rows in
        Alcotest.(check bool) "the row is a pass" true
          (row.Finding.severity = Finding.Info);
        check_has_substring "the row names the imported declaration"
          "invariant `dup` (imported from ShadowAttribUsedLib) holds at the \
           initial state" row.Finding.message;
        Alcotest.(check bool) "the unrelated module is never named" false
          (has_substring row.Finding.message "ShadowAttribUnrelatedLib"))

(* a pass row fires for an imported-only set. A
   local-only passing set reports a plain pass with no QL010 row. *)
let test_full_local_only_pass_is_plain () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "local_pass_only" (fun result ->
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "LocalPassOnly")
            result.Lint.report.Report.findings
        in
        Alcotest.(check int) "a local-only pass names nothing" 0
          (List.length rows);
        let doc = Report.json result.Lint.report in
        Alcotest.(check (option string)) "the row is a plain pass"
          (Some "pass")
          (status_of_check_in doc "QL010" "LocalPassOnly"))

(* A mixed local and imported passing set contains a local declaration, so it
   reports a plain pass as well. *)
let test_full_mixed_pass_is_plain () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "local_mixed_pass" (fun result ->
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "LocalMixedPass")
            result.Lint.report.Report.findings
        in
        Alcotest.(check int) "a mixed pass names nothing" 0 (List.length rows);
        let doc = Report.json result.Lint.report in
        Alcotest.(check (option string)) "the row is a plain pass"
          (Some "pass")
          (status_of_check_in doc "QL010" "LocalMixedPass"))

(* The supplied-name census is the audited unit's invariant set: a qualified
   import (`import M`) pulls its declarations in under the `M::` prefix, which
   the drive for the entry module cannot resolve, so a name declared only
   through a qualified import is refused as naming no invariant of the audited
   unit - never accepted and then failed by the drive. *)
let test_full_supplied_inv_qualified_refused () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "dup" ] }
        (fixture_path "supplied_inv_qualified")
    with
    | Ok _ -> failf "a qualified-import declaration must not resolve as a supplied name"
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        Alcotest.(check bool) "the refusal names the audited unit" true
          (has_substring text "names no invariant of the audited unit");
        Alcotest.(check bool) "the drive never ran the unresolvable name" false
          (has_substring text "did not execute")

(* The note's census: a unit whose only invariant declarations arrive through
   qualified imports declares no evaluable invariant in its own set, so QL010
   takes the not-evaluated note rather than a pass row or a silent pass. *)
let test_full_qualified_import_note () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    with_full "qualified_inv_only" (fun result ->
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.module_name = "QualifiedInvOnly")
            result.Lint.report.Report.findings
        in
        Alcotest.(check int) "one QL010 row on the entry module" 1
          (List.length rows);
        let row = List.hd rows in
        Alcotest.(check bool) "the not-evaluated note is stated" true
          (has_substring row.Finding.message "was not evaluated");
        Alcotest.(check bool) "the note is a warn, not an info" true
          (row.Finding.severity = Finding.Warn);
        Alcotest.(check bool) "nothing claims a qualified declaration was checked"
          false (has_substring row.Finding.message "imported from");
        let doc = Report.json result.Lint.report in
        Alcotest.(check (option string)) "the QL010 row is a warn" (Some "warn")
          (status_of_check_in doc "QL010" "QualifiedInvOnly"))

(* The boundary: the not-evaluated note survives when the audited unit
   declares no invariant at all - nothing local and nothing imported. *)
let test_full_no_invariant_note () =
  with_full "full_clean" (fun result ->
      let rows =
        List.filter
          (fun (f : Finding.finding) -> f.Finding.check = Finding.QL010)
          result.Lint.report.Report.findings
      in
      Alcotest.(check int) "one QL010 row" 1 (List.length rows);
      let row = List.hd rows in
      Alcotest.(check bool) "the note is stated" true
        (has_substring row.Finding.message "was not evaluated");
      Alcotest.(check bool) "the note is a warn, not an info" true
        (row.Finding.severity = Finding.Warn);
      let doc = Report.json result.Lint.report in
      Alcotest.(check (option string)) "the QL010 row is a warn" (Some "warn")
        (status_of_check doc "QL010"))

(* The auto-check message once carried a hardcoded release, so a 0.35-keyed
   drive reported a 0.34 check. The wording is built from the drive label the
   run took. *)
let test_ql010_wording_keyed_on_drive () =
  Alcotest.(check string) "a 0.35 release labels 0.35" "0.35"
    (Run_checks.version_label "0.35.0");
  Alcotest.(check string) "a 0.34.1 release labels 0.34" "0.34"
    (Run_checks.version_label "0.34.1");
  Alcotest.(check string) "a 1.0.0 release labels 1.0" "1.0"
    (Run_checks.version_label "1.0.0");
  Alcotest.(check string) "an unparseable release takes no version claim"
    "the observed release" (Run_checks.version_label "garbage");
  Alcotest.(check string) "the local message carries the drive"
    "declared invariant `bad` is violated at the initial state (auto-checked by quint 0.35)"
    (Run_checks.auto_check_wording ~drive_label:"0.35" Run_checks.Local "bad");
  Alcotest.(check string) "the imported message names the declaring module"
    "invariant `bad` (imported from lib) is violated at the initial state (auto-checked by quint 0.35)"
    (Run_checks.auto_check_wording ~drive_label:"0.35"
       (Run_checks.Imported "lib") "bad");
  Alcotest.(check string) "the unresolved message states the audited unit"
    "an invariant of the audited unit is violated at the initial state (auto-checked by quint 0.35): bad"
    (Run_checks.auto_check_wording ~drive_label:"0.35" Run_checks.Unresolved
       "bad")

(* when the unit's IR cannot name the declaring
   module, the pass row says so instead of naming an unrelated one. *)
let test_pass_wording_unresolved () =
  Alcotest.(check string)
    "the unresolved pass states the missing attribution"
    "invariant `dup` (declaring module not resolved) holds at the initial \
     state (auto-checked by quint 0.34)"
    (Run_checks.auto_check_pass_message ~drive_label:"0.34" ~auto_checked:true
       [ { Run_checks.evaluated_name = "dup"; origin = Run_checks.Unresolved } ])

(* A wrapper that drops --out-itf from run invocations: the coverage run
   passes (rc 0) but writes no evidence. *)
let noitf_wrapper () =
  let real =
    match Quint_parse.resolve ~quint:None with
    | Ok p -> p
    | Error reason -> failf "quint not resolved: %s" reason
  in
  let path = Filename.temp_file "quint-noitf" ".sh" in
  let script =
    Printf.sprintf
      "#!/bin/sh\n\
       real=%s\n\
       if [ \"$1\" = \"run\" ]; then\n\
      \  args=\"\"\n\
      \  for a in \"$@\"; do\n\
      \    case \"$a\" in --out-itf=*) ;; *) args=\"$args $a\" ;; esac\n\
      \  done\n\
      \  exec \"$real\" $args\n\
       fi\n\
       exec \"$real\" \"$@\"\n"
      (Filename.quote real)
  in
  let oc = open_out path in
  output_string oc script;
  close_out oc;
  Unix.chmod path 0o755;
  path

let test_full_missing_itf_evidence () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let wrapper = noitf_wrapper () in
    Fun.protect
      ~finally:(fun () -> Sys.remove wrapper)
      (fun () ->
        match
          Lint.run_full
            { Lint.quint = Some wrapper; threshold = `Fail }
            full_config (fixture_path "full_clean")
        with
        | Ok result ->
            failf
              "missing ITF evidence produced a report (exit %d) instead of a \
               did-not-run diagnostic"
              result.Lint.report.Report.exit_code
        | Error (Analysis.Run_failed { stage; reason }) ->
            Alcotest.(check string) "coverage stage" "QL004 action coverage"
              stage;
            check_has_substring "diagnostic names the missing evidence"
              "no ITF evidence" reason
        | Error error ->
            failf "unexpected analysis error: %s"
              (Analysis.describe ~quint_path:"quint" error))

(* A shell wrapper around the resolved quint binary: [body] runs with `real`
   bound to quint and receives quint's argv unchanged. *)
let quint_wrapper name body =
  let real =
    match Quint_parse.resolve ~quint:None with
    | Ok p -> p
    | Error reason -> failf "quint not resolved: %s" reason
  in
  let path = Filename.temp_file name ".sh" in
  let oc = open_out path in
  Printf.fprintf oc "#!/bin/sh\nreal=%s\n%s\n" (Filename.quote real) body;
  close_out oc;
  Unix.chmod path 0o755;
  path

(* Run normally, then truncate every written ITF file to zero bytes
   (present but undecodable evidence). *)
let truncate_itf_wrapper () =
  quint_wrapper "quint-truncate-itf"
    {|
pattern=""
for a in "$@"; do
  case "$a" in
    --out-itf=*) pattern="${a#--out-itf=}" ;;
  esac
done
"$real" "$@"
rc=$?
if [ -n "$pattern" ]; then
  base="${pattern%\{seq\}.itf.json}"
  for f in "${base}"*.itf.json; do
    if [ -e "$f" ]; then : > "$f"; fi
  done
fi
exit $rc
|}

(* Run normally, then make every written ITF file unreadable (a Sys_error at
   decode time). *)
let chmod_itf_wrapper () =
  quint_wrapper "quint-chmod-itf"
    {|
pattern=""
for a in "$@"; do
  case "$a" in
    --out-itf=*) pattern="${a#--out-itf=}" ;;
  esac
done
"$real" "$@"
rc=$?
if [ -n "$pattern" ]; then
  base="${pattern%\{seq\}.itf.json}"
  for f in "${base}"*.itf.json; do
    if [ -e "$f" ]; then chmod 000 "$f"; fi
  done
fi
exit $rc
|}

(* Run normally, then keep only trace 0 of the written ITF files (partial
   evidence). *)
let keep_first_itf_wrapper () =
  quint_wrapper "quint-partial-itf"
    {|
pattern=""
for a in "$@"; do
  case "$a" in
    --out-itf=*) pattern="${a#--out-itf=}" ;;
  esac
done
"$real" "$@"
rc=$?
if [ -n "$pattern" ]; then
  base="${pattern%\{seq\}.itf.json}"
  keep="${base}0.itf.json"
  for f in "${base}"*.itf.json; do
    if [ "$f" != "$keep" ]; then rm -f "$f"; fi
  done
fi
exit $rc
|}

let with_wrapper ?(invariants = []) name wrapper f =
  Fun.protect
    ~finally:(fun () -> Sys.remove wrapper)
    (fun () ->
      match
        Lint.run_full { Lint.quint = Some wrapper; threshold = `Fail }
          { full_config with Lint.invariants }
          (fixture_path name)
      with
      | Ok result -> f result
      | Error error ->
          Error
            (Analysis.describe ~quint_path:"quint" error))

(* ITF files that exist but cannot be decoded are analysis-incomplete
   evidence, not zero coverage: exit 2, never a warn-only report. *)
let test_full_corrupt_itf_evidence () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let wrapper = truncate_itf_wrapper () in
    match
      with_wrapper "full_clean" wrapper (fun result -> Ok result)
    with
    | Ok result ->
        failf
          "corrupt ITF evidence produced a report (exit %d) instead of a \
           did-not-run diagnostic"
          result.Lint.report.Report.exit_code
    | Error reason ->
        check_has_substring "diagnostic names the coverage stage"
          "QL004 action coverage" reason;
        check_has_substring "diagnostic names the undecodable evidence"
          "could not be decoded" reason

(* A decodable trace whose states carry no state object is
   not observed evidence. Five empty-state files, and five files whose states
   are scalars, both read as zero observed states - the coverage verdict is
   about states, not files. *)
let rewritten_itf_wrapper name content =
  quint_wrapper name
    (Printf.sprintf
       {|
pattern=""
for a in "$@"; do
  case "$a" in
    --out-itf=*) pattern="${a#--out-itf=}" ;;
  esac
done
"$real" "$@"
rc=$?
if [ -n "$pattern" ]; then
  base="${pattern%%\{seq\}.itf.json}"
  for f in "${base}"*.itf.json; do
    if [ -e "$f" ]; then printf '%%s' '%s' > "$f"; fi
  done
fi
exit $rc
|}
       content)

let empty_state_itf_wrapper () =
  rewritten_itf_wrapper "quint-empty-state-itf" {|{"states": []}|}

let scalar_state_itf_wrapper () =
  rewritten_itf_wrapper "quint-scalar-state-itf" {|{"states": [1,2]}|}

let test_full_zero_state_itf_evidence () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let expect_zero_states label wrapper =
      match with_wrapper "full_clean" wrapper (fun result -> Ok result) with
      | Ok result ->
          failf
            "%s: zero observed states produced a report (exit %d) instead of a \
             did-not-run diagnostic"
            label result.Lint.report.Report.exit_code
      | Error reason ->
          check_has_substring
            (label ^ ": names the coverage stage")
            "QL004 action coverage" reason;
          check_has_substring
            (label ^ ": names zero observed states")
            "no observed states" reason;
          check_has_substring
            (label ^ ": names the file count read")
            "5 ITF trace files" reason
    in
    expect_zero_states "empty states" (empty_state_itf_wrapper ());
    expect_zero_states "scalar states" (scalar_state_itf_wrapper ())

(* A state object is an observation only when it binds at
   least one variable. Empty objects, #meta-only objects and action-marker-only
   shells are analysis-incomplete evidence (exit 2). A
   genuine trace still analyses. *)
let object_shell_itf_wrapper () =
  rewritten_itf_wrapper "quint-object-shell-itf" {|{"states": [{}]}|}

let meta_only_itf_wrapper () =
  rewritten_itf_wrapper "quint-meta-only-itf"
    {|{"states": [{"#meta": {"index": 0}}]}|}

let marker_only_itf_wrapper () =
  rewritten_itf_wrapper "quint-marker-only-itf"
    {|{"states": [{"mbt::actionTaken": "advance"}]}|}

let vars_empty_itf_wrapper () =
  rewritten_itf_wrapper "quint-vars-empty-itf" {|{"states": [{"vars": {}}]}|}

let test_full_shell_state_itf_evidence () =
  if not (quint_available ()) then Alcotest.skip ()
  else begin
    let expect_no_observed label wrapper =
      match with_wrapper "full_clean" wrapper (fun result -> Ok result) with
      | Ok result ->
          failf
            "%s: a state shell produced a report (exit %d) instead of a \
             did-not-run diagnostic"
            label result.Lint.report.Report.exit_code
      | Error reason ->
          check_has_substring
            (label ^ ": names the coverage stage")
            "QL004 action coverage" reason;
          check_has_substring
            (label ^ ": names zero observed states")
            "no observed states" reason
    in
    expect_no_observed "empty object states" (object_shell_itf_wrapper ());
    expect_no_observed "#meta-only states" (meta_only_itf_wrapper ());
    expect_no_observed "action-marker-only states" (marker_only_itf_wrapper ());
    expect_no_observed "empty vars container" (vars_empty_itf_wrapper ());
    match
      with_wrapper "full_clean" (keep_first_itf_wrapper ()) (fun result ->
          Ok result)
    with
    | Error reason -> failf "genuine trace failed the analysis: %s" reason
    | Ok result ->
        Alcotest.(check int) "genuine trace still exits 0" 0
          result.Lint.report.Report.exit_code
  end

(* Report-health mirror (spec/irdecode.qnt).
   A junk-valued binding plus an action marker is not an observation.
   A file mixing accepted and refused states discloses the refused
   count, not only the file-level counts. *)
let junk_value_itf_wrapper () =
  rewritten_itf_wrapper "quint-junk-value-itf"
    {|{"states": [{"x": null, "mbt::actionTaken": "advance"}]}|}

let vars_junk_entry_itf_wrapper () =
  rewritten_itf_wrapper "quint-vars-junk-entry-itf"
    {|{"states": [{"vars": {"x": {}}}]}|}

let test_full_junk_value_itf_evidence () =
  if not (quint_available ()) then Alcotest.skip ()
  else begin
    let expect_no_observed label wrapper =
      match with_wrapper "full_clean" wrapper (fun result -> Ok result) with
      | Ok result ->
          failf
            "%s: a junk-valued state produced a report (exit %d) instead of a \
             did-not-run diagnostic"
            label result.Lint.report.Report.exit_code
      | Error reason ->
          check_has_substring (label ^ ": names zero observed states")
            "no observed states" reason
    in
    expect_no_observed "null binding" (junk_value_itf_wrapper ());
    expect_no_observed "empty-object vars entry" (vars_junk_entry_itf_wrapper ())
  end

let mixed_first_itf_wrapper () =
  quint_wrapper "quint-mixed-first-itf"
    {|
pattern=""
for a in "$@"; do
  case "$a" in
    --out-itf=*) pattern="${a#--out-itf=}" ;;
  esac
done
"$real" "$@"
rc=$?
if [ -n "$pattern" ]; then
  base="${pattern%\{seq\}.itf.json}"
  first="${base}0.itf.json"
  if [ -e "$first" ]; then
    printf '%s' '{"states": [{}, {"vars": {"x": 0}}, {"vars": {"x": 1}}]}' > "$first"
  fi
fi
exit $rc
|}

let test_full_refused_state_disclosed () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    match
      with_wrapper "full_clean" (mixed_first_itf_wrapper ()) (fun result ->
          Ok result)
    with
    | Error reason -> failf "mixed evidence failed the analysis: %s" reason
    | Ok result ->
        Alcotest.(check int) "mixed evidence still exits 0" 0
          result.Lint.report.Report.exit_code;
        let disclosed message =
          has_substring message "refused" && has_substring message "1"
        in
        let finding =
          List.find_map
            (fun f ->
              if disclosed f.Finding.message then Some f.Finding.message
              else None)
            result.Lint.report.Report.findings
        in
        (match finding with
        | Some message ->
            check_has_substring "human report carries the refused count" message
              result.Lint.human
        | None ->
            Alcotest.fail
              "the report does not disclose the refused state count")

(* The decode diagnostic names the evidence by ROLE, so
   two runs on identical input produce byte-equal text. The absolute path it
   used to interpolate carried the per-run random temp name. *)
let test_full_corrupt_itf_diagnostic_stable () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let wrapper = truncate_itf_wrapper () in
    Fun.protect
      ~finally:(fun () -> Sys.remove wrapper)
      (fun () ->
        let describe () =
          match
            Lint.run_full
              { Lint.quint = Some wrapper; threshold = `Fail }
              full_config (fixture_path "full_clean")
          with
          | Ok result ->
              failf
                "corrupt ITF evidence produced a report (exit %d) instead of a \
                 did-not-run diagnostic"
                result.Lint.report.Report.exit_code
          | Error error -> Analysis.describe ~quint_path:"quint" error
        in
        let first = describe () and second = describe () in
        Alcotest.(check string) "decode diagnostic is byte-stable unmasked"
          first second)

(* The Sys_error diagnostic names the evidence by ROLE too.
   Two runs on identical input are byte-equal unmasked and never name the
   per-run temp file. *)
let test_full_unreadable_itf_diagnostic_stable () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let wrapper = chmod_itf_wrapper () in
    Fun.protect
      ~finally:(fun () -> Sys.remove wrapper)
      (fun () ->
        let describe () =
          match
            Lint.run_full
              { Lint.quint = Some wrapper; threshold = `Fail }
              full_config (fixture_path "full_clean")
          with
          | Ok result ->
              failf
                "unreadable ITF evidence produced a report (exit %d) instead \
                 of a did-not-run diagnostic"
                result.Lint.report.Report.exit_code
          | Error error -> Analysis.describe ~quint_path:"quint" error
        in
        let first = describe () and second = describe () in
        Alcotest.(check string)
          "unreadable diagnostic is byte-stable unmasked" first second;
        check_has_substring "diagnostic keeps the errno text"
          "Permission denied" first;
        Alcotest.(check bool) "diagnostic does not name the temp evidence"
          false (has_substring first "quint-audit-itf-"))

(* Partial ITF evidence is analysed, and the report discloses the count
   it read. *)
let test_full_partial_itf_evidence () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let wrapper = keep_first_itf_wrapper () in
    match with_wrapper "full_clean" wrapper (fun result -> Ok result) with
    | Error reason -> failf "partial evidence failed the analysis: %s" reason
    | Ok result ->
        Alcotest.(check int) "partial evidence still exits 0" 0
          result.Lint.report.Report.exit_code;
        let ql004 =
          List.filter
            (fun f -> f.Finding.check = Finding.QL004)
            result.Lint.report.Report.findings
        in
        Alcotest.(check bool) "partial evidence is disclosed" true
          (List.exists
             (fun f ->
               has_substring f.Finding.message "partial ITF evidence"
               && has_substring f.Finding.message "1 of 5")
             ql004)

(* The human report states the evidence it analysed, matching the JSON's
   "partial ITF evidence: analysed 1 of 5 sampled trace files
   (6 states)". *)
let test_full_partial_itf_human_count () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let wrapper = keep_first_itf_wrapper () in
    match with_wrapper "full_clean" wrapper (fun result -> Ok result) with
    | Error reason -> failf "partial evidence failed the analysis: %s" reason
    | Ok result -> (
        match
          List.find_map
            (fun f ->
              if
                f.Finding.check = Finding.QL004
                && f.Finding.severity = Finding.Info
              then Some f.Finding.message
              else None)
            result.Lint.report.Report.findings
        with
        | None -> Alcotest.fail "no partial-evidence Info finding"
        | Some message ->
            check_has_substring "human report carries the JSON message" message
              result.Lint.human)

(* A supplied --invariant name resolves to a declaration or it is a
   usage error; it is never silently dropped. *)
let invariant_usage_error name invariants =
  if not (quint_available ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants }
        (fixture_path name)
    with
    | Ok result ->
        failf
          "a supplied --invariant name produced a report (exit %d) instead of \
           a usage diagnostic"
          result.Lint.report.Report.exit_code
    | Error (Analysis.Run_failed { stage; reason }) -> (stage, reason)
    | Error error ->
        failf "unexpected analysis error: %s"
          (Analysis.describe ~quint_path:"quint" error)

let test_full_invariant_name_missing () =
  let _stage, reason = invariant_usage_error "full_clean" [ "nope" ] in
  check_has_substring "diagnostic names the audited unit"
    "no invariant of the audited unit" reason;
  check_has_substring "diagnostic names the supplied name" "nope" reason

(* a supplied name that resolves in NO
   module of the file is still the contracted usage error (exit 2) - the
   per-unit skip never hides a name the whole file lacks. *)
let test_full_supplied_nowhere_still_usage_error () =
  let _stage, reason =
    invariant_usage_error "supplied_sibling_nowhere" [ "nosuch" ]
  in
  check_has_substring "the refusal names the audited unit"
    "names no invariant of the audited unit" reason;
  check_has_substring "the refusal names the supplied name" "nosuch" reason

(* a nullary `val init` in the entry module
   itself. The module is then not hostable - an `init` that is not an action
   gives the drive no run to start (quint refuses the name, QNT501, measured
   on both pins) - and no module in the file has an `init` action, so the
   supplied name is the contracted usage error naming the module that cannot
   host the run and the reason. Before the fix the audit read the val as
   hostable, attempted the drive and reported a QL007 row against the val
   declaration. The exit-code convention is unchanged: this stays a usage
   error under exit 2. *)
let test_full_supplied_entry_val_init () =
  let _stage, reason =
    invariant_usage_error "supplied_entry_val_init" [ "safety" ]
  in
  check_has_substring "the refusal names the module that fails hostability"
    "module `SuppliedEntryValInit` cannot host an invariant run" reason;
  check_has_substring "the refusal states the qualifier reason"
    "its `init` is a val declaration, not an action" reason;
  Alcotest.(check bool) "the old false wording is gone" false
    (has_substring reason "names no invariant of the audited unit")

(* no module in the file has an `init` action, so no supplied name
   can be evaluated: resolution fails with the contracted usage error rather
   than skipping every module silently. The usage diagnostic names the module
   that fails hostability and the reason - per-module truth, never a wording
   that is false for the module it describes. *)
let test_full_supplied_no_init_anywhere () =
  let _stage, reason =
    invariant_usage_error "supplied_no_init_anywhere" [ "safety" ]
  in
  check_has_substring "the refusal names the module that fails hostability"
    "module `SuppliedNoInitAnywhere` cannot host an invariant run" reason;
  check_has_substring "the refusal states the hostability reason"
    "its audited unit has no `init` action" reason

(* The named re-export admits the names quint resolves at the entry, never
   the whole library. The unre-exported sibling `cap` stays outside the ENTRY's
   audited unit, and the entry no longer refuses the run - the units whose
   scope hosts the name drive it and report per-unit (the library's local
   fail, the middle's imported fail), while the entry reports that its unit
   hosts no supplied name. *)
let test_full_export_named_sibling_outside () =
  with_full ~invariants:[ "cap" ] "export_named_subset" (fun result ->
      Alcotest.(check int) "the sibling violations exit 1" 1
        result.Lint.report.Report.exit_code;
      let rows module_name =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = module_name)
          result.Lint.report.Report.findings
      in
      let lib_rows = rows "ExportNamedLib" in
      Alcotest.(check int) "one QL010 row on the declaring library" 1
        (List.length lib_rows);
      let lib_row = List.hd lib_rows in
      Alcotest.(check bool) "the library's row is a local fail" true
        (lib_row.Finding.severity = Finding.Fail);
      check_has_substring "the library evaluates its own declaration"
        "invariant `cap` is false at the initial state" lib_row.Finding.message;
      let mid_rows = rows "ExportNamedMid" in
      Alcotest.(check int) "one QL010 row on the wildcard middle" 1
        (List.length mid_rows);
      check_has_substring "the middle names the imported declaration"
        "invariant `cap` (imported from ExportNamedLib) is false at the \
         initial state"
        (List.hd mid_rows).Finding.message;
      let entry_rows = rows "ExportNamedEntry" in
      Alcotest.(check int) "one QL010 row on the entry" 1
        (List.length entry_rows);
      Alcotest.(check bool) "the entry's row is the not-evaluated note" true
        ((List.hd entry_rows).Finding.severity = Finding.Warn);
      Alcotest.(check bool) "the entry never evaluates cap" false
        (has_substring (List.hd entry_rows).Finding.message "invariant `cap`"))

(* The wildcard route: the leaf's sibling `cap` stays outside the entry's audited
   unit, and the entry no longer refuses - the drivable units whose scope
   hosts the name drive it and report per-unit, while the entry reports that
   its unit hosts no supplied name. *)
let test_full_export_wild_indirect_sibling () =
  with_full ~invariants:[ "cap" ] "export_wild_indirect" (fun result ->
      Alcotest.(check int) "the sibling violations exit 1" 1
        result.Lint.report.Report.exit_code;
      let rows module_name =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = module_name)
          result.Lint.report.Report.findings
      in
      let lib_rows = rows "ExportWildIndirectLib" in
      Alcotest.(check int) "one QL010 row on the declaring library" 1
        (List.length lib_rows);
      Alcotest.(check bool) "the library's row is a fail" true
        ((List.hd lib_rows).Finding.severity = Finding.Fail);
      let entry_rows = rows "ExportWildIndirectEntry" in
      Alcotest.(check int) "one QL010 row on the entry" 1
        (List.length entry_rows);
      Alcotest.(check bool) "the entry's row is the not-evaluated note" true
        ((List.hd entry_rows).Finding.severity = Finding.Warn);
      Alcotest.(check bool) "the entry never evaluates cap" false
        (has_substring (List.hd entry_rows).Finding.message "invariant `cap`"))

(* The qualified import stays outside the unit: the only module that declares
   `shared` is drivable, but the
   entry reaches it through a qualified import, so it stays outside the entry's
   audited unit. The entry no longer refuses: the library's own unit drives the
   name (a local pass - no row), and the entry reports that its unit hosts no
   supplied name. *)
let test_full_supplied_qualified_not_rescued () =
  with_full ~invariants:[ "shared" ] "supplied_qualified_hostable"
    (fun result ->
      (* The exit is 1 on the entry's own QL004 witness gap (the entry has no
         state-reading val to serve as a witness), never the old exit 2
         refusal. *)
      Alcotest.(check int) "the file exits 1, never the old exit 2" 1
        result.Lint.report.Report.exit_code;
      let rows module_name =
        List.filter
          (fun (f : Finding.finding) ->
            f.Finding.check = Finding.QL010
            && f.Finding.module_name = module_name)
          result.Lint.report.Report.findings
      in
      Alcotest.(check int)
        "the library's local pass reports no row (plain pass)" 0
        (List.length (rows "SuppliedQualHostLib"));
      let entry_rows = rows "SuppliedQualHost" in
      Alcotest.(check int) "one QL010 row on the entry" 1
        (List.length entry_rows);
      Alcotest.(check bool) "the entry's row is the not-evaluated note" true
        ((List.hd entry_rows).Finding.severity = Finding.Warn);
      Alcotest.(check bool) "the entry never evaluates shared" false
        (has_substring (List.hd entry_rows).Finding.message "shared"))

let test_full_invariant_name_action () =
  let _stage, reason = invariant_usage_error "full_clean" [ "advance" ] in
  check_has_substring "diagnostic names the declaration" "advance" reason;
  check_has_substring "diagnostic names the shape" "action" reason

(* fc8 analog: a pure def shape is not an invariant subject, even though quint
   would evaluate it. Before the fix this run reported exit 1 from QP002 and
   the false "no --invariant declaration was supplied" warn. *)
let test_full_invariant_name_pure_def () =
  let _stage, reason =
    invariant_usage_error "full_invariant_puredef" [ "readsState" ]
  in
  check_has_substring "diagnostic names the declaration" "readsState" reason;
  check_has_substring "diagnostic names the shape" "pure def" reason

let test_full_invariant_name_pure_val () =
  let _stage, reason =
    invariant_usage_error "full_invariant_pureval" [ "voidP" ]
  in
  check_has_substring "diagnostic names the declaration" "voidP" reason;
  check_has_substring "diagnostic names the shape" "pure val" reason

(* Quint's refusal to evaluate a non-boolean invariant (QNT500) is a
   run error, not a QL010 violation. *)
let test_full_invariant_nonboolean () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "nonBoolean" ] }
        (fixture_path "full_invariant_nonboolean")
    with
    | Ok result ->
        failf
          "a non-boolean invariant produced a report (exit %d) instead of a \
           run-error diagnostic"
          result.Lint.report.Report.exit_code
    | Error (Analysis.Run_failed { stage; reason }) ->
        check_has_substring "diagnostic names the QL010 stage" "QL010" stage;
        check_has_substring "diagnostic names the QNT code" "QNT500" reason
    | Error error ->
        failf "unexpected analysis error: %s"
          (Analysis.describe ~quint_path:"quint" error)

(* The failure-marker match is structural. A run whose output carries an
   unrelated QNT-tagged warning is still a did-not-run, and the false-init
   detail is not replaced by that line. *)
let passthrough_wrapper () =
  quint_wrapper "quint-passthrough" {|
exec "$real" "$@"
|}

let qntnote_wrapper () =
  quint_wrapper "quint-qntnote"
    {|
"$real" "$@"
rc=$?
printf '%s\n' "warning: [QNT000] unrelated diagnostic line" >&2
exit $rc
|}

let masked_wrapper () =
  quint_wrapper "quint-masked"
    {|
if [ "$1" = "run" ]; then
  "$real" "$@" >/dev/null 2>&1
  exit 1
fi
exec "$real" "$@"
|}

let masked_note_wrapper note =
  quint_wrapper "quint-masked-note"
    (Printf.sprintf
       {|
if [ "$1" = "run" ]; then
  "$real" "$@" >/dev/null 2>&1
  printf '%%s\n' "%s" >&2
  exit 1
fi
exec "$real" "$@"
|}
       note)

let test_full_failure_marker_structural () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let expect_did_not_run label wrapper =
      match with_wrapper "full_clean" wrapper (fun result -> Ok result) with
      | Ok result ->
          failf "%s: the masked run produced a report (exit %d)" label
            result.Lint.report.Report.exit_code
      | Error reason ->
          check_has_substring (label ^ ": did-not-run diagnostic")
            "did not complete" reason
    in
    expect_did_not_run "masked crash" (masked_wrapper ());
    expect_did_not_run "masked crash with an unrelated QNT note"
      (masked_note_wrapper
         "warning: [QNT000] transport layer note");
    expect_did_not_run "masked crash with a lowercase QNT tag"
      (masked_note_wrapper "error: [qnt404] lowercased tag note")

let test_full_false_init_detail () =
  if not (quint_available ()) then Alcotest.skip ()
  else
    let message_of wrapper =
      match
        with_wrapper ~invariants:[ "inRange" ] "full_init_false" wrapper
          (fun result -> Ok result)
      with
      | Error reason -> failf "a false init failed the analysis: %s" reason
      | Ok result ->
          Alcotest.(check int) "false init still exits 1" 1
            result.Lint.report.Report.exit_code;
          match
            List.find_map
              (fun f ->
                if
                  f.Finding.check = Finding.QL007
                  && f.Finding.severity = Finding.Fail
                then Some f.Finding.message
                else None)
              result.Lint.report.Report.findings
          with
          | Some message -> message
          | None -> failf "a false init has no QL007 fail"
    in
    let plain = message_of (passthrough_wrapper ()) in
    let noted = message_of (qntnote_wrapper ()) in
    check_has_substring "control detail is the false-init shape"
      "init returns false" plain;
    Alcotest.(check string)
      "the unrelated QNT note does not change the detail" plain noted;
    Alcotest.(check bool) "no error attribution from the unrelated note" false
      (has_substring noted "raises an error")

(* A wrapper that rewrites one output line so the init error shape no longer
   matches: the declared-observation matcher must fail closed (no skip row,
   the failure reports as before). *)
let doctored_init_wrapper name marker replacement =
  quint_wrapper name
    (Printf.sprintf
       {|
out="${TMPDIR:-/tmp}/quint-doctor-$$.out"
err="${TMPDIR:-/tmp}/quint-doctor-$$.err"
"$real" "$@" >"$out" 2>"$err"
rc=$?
/bin/cat "$out"
while IFS= read -r line; do
  case "$line" in
    *"%s"*) printf '%%s\n' "%s" ;;
    *) printf '%%s\n' "$line" ;;
  esac
done < "$err" >&2
/bin/rm -f "$out" "$err"
exit $rc
|}
       marker replacement)

(* The format-drift guard: the init-layer tie reads the refusal location
   inside a unit observation span. A doctored refusal that carries no location
   inside a declared observation span emits no skip row and still fails the
   run; a doctored excerpt line changes nothing, because the excerpt text is
   not read. *)
let test_full_init_skip_format_drift_fail_closed () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    let run_doctored marker replacement =
      let wrapper =
        doctored_init_wrapper "quint-doctor-init" marker replacement
      in
      with_wrapper "declared_observation_unbounded" wrapper (fun result ->
          Ok result)
    in
    let expect_no_skip label marker replacement =
      match run_doctored marker replacement with
      | Error reason -> failf "%s: unexpected analysis error: %s" label reason
      | Ok result ->
          Alcotest.(check int) (label ^ ": exits 1") 1
            result.Lint.report.Report.exit_code;
          let findings = findings_of result in
          Alcotest.(check bool) (label ^ ": no init skip row") false
            (List.exists
               (fun (f : Finding.finding) ->
                 has_substring f.Finding.message
                   "init observation auto-check skipped")
               findings);
          Alcotest.(check bool) (label ^ ": the init failure still reports")
            true
            (List.exists
               (fun (f : Finding.finding) ->
                 f.Finding.check = Finding.QL007
                 && f.Finding.severity = Finding.Fail
                 && has_substring f.Finding.message "init raises an error")
               findings)
    in
    let expect_skip label marker replacement =
      match run_doctored marker replacement with
      | Error reason -> failf "%s: unexpected analysis error: %s" label reason
      | Ok result ->
          Alcotest.(check int) (label ^ ": exits 0") 0
            result.Lint.report.Report.exit_code;
          Alcotest.(check bool) (label ^ ": the init skip row lands") true
            (List.exists
               (fun (f : Finding.finding) ->
                 has_substring f.Finding.message
                   "init observation auto-check skipped")
               (findings_of result))
    in
    (match
       Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
         (fixture_path "declared_observation_unbounded")
     with
    | Error error ->
        failf "control run failed: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check bool)
          "control: the current init error shape emits the skip row" true
          (List.exists
             (fun (f : Finding.finding) ->
               has_substring f.Finding.message
                 "init observation auto-check skipped")
             (findings_of result)));
    expect_no_skip "a different QNT code" "QNT501"
      " Error [QNT503]: Division by zero";
    expect_no_skip "a location outside every observation span fails closed"
      "  at " "  at /tmp/elsewhere.qnt:1:1";
    expect_no_skip "a malformed location line fails closed" "  at "
      "  at not-a-location";
    expect_skip "a doctored excerpt line does not break the location tie"
      "observation unbounded"
      "  7:   val ghost = and { Nat.forall(n => x + n >= x) }"

(* ---------- spec-cell and README sync ---------- *)

let find_sub haystack needle =
  let n = String.length needle and h = String.length haystack in
  let rec go i =
    if i + n > h then None
    else if String.sub haystack i n = needle then Some i
    else go (i + 1)
  in
  go 0

let quoted_after line marker =
  match find_sub line marker with
  | None -> None
  | Some i ->
      let start = i + String.length marker in
      (match String.index_from_opt line start '"' with
      | None -> None
      | Some j -> Some (String.sub line start (j - start)))

let source_lines path = String.split_on_char '\n' (read_file path)

(* Dune runs the suite from _build/default/test; a direct run from the
   project root resolves the same files through the second candidate. *)
let pick paths =
  match List.find_opt Sys.file_exists paths with
  | Some path -> path
  | None -> List.hd paths

let spec_cell_map_path =
  pick [ "../docs/spec-cell-map.jdn"; "docs/spec-cell-map.jdn" ]

let readme_path = pick [ "../README.md"; "README.md" ]
let cli_source_path = pick [ "../bin/quint_audit_cli.ml"; "bin/quint_audit_cli.ml" ]

let test_source_path =
  pick [ "test_quint_audit.ml"; "test/test_quint_audit.ml" ]

let spec_files =
  [
    ("qcalc.qnt", pick [ "../spec/qcalc.qnt"; "spec/qcalc.qnt" ]);
    ("rundisc.qnt", pick [ "../spec/rundisc.qnt"; "spec/rundisc.qnt" ]);
    ("irdecode.qnt", pick [ "../spec/irdecode.qnt"; "spec/irdecode.qnt" ]);
  ]

let invariant_names path =
  List.filter_map
    (fun line ->
      let t = String.trim line in
      if String.length t > 4 && String.sub t 0 4 = "val " then
        let rest = String.sub t 4 (String.length t - 4) in
        let name =
          match String.index_opt rest ' ' with
          | Some i -> String.sub rest 0 i
          | None -> rest
        in
        if String.length name > 2 && name.[0] = 'i' && name.[1] = '_' then
          Some name
        else None
      else None)
    (source_lines path)

let suite_cell_names path =
  let text = read_file path in
  let quoted_strings marker =
    let n = String.length text and m = String.length marker in
    let rec scan i acc =
      if i + m > n then List.rev acc
      else if String.sub text i m = marker then
        match String.index_from_opt text (i + m) '"' with
        | None -> List.rev acc
        | Some q -> (
            match String.index_from_opt text (q + 1) '"' with
            | None -> List.rev acc
            | Some e ->
                let s = String.sub text (q + 1) (e - q - 1) in
                scan (e + 1) (s :: acc))
      else scan (i + 1) acc
    in
    scan 0 []
  in
  quoted_strings "Alcotest.test_case" @ quoted_strings "~name:"

let normalise_ws s =
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let rec skip_spaces j =
    if j < n && (s.[j] = ' ' || s.[j] = '\t') then skip_spaces (j + 1) else j
  in
  let rec go i spaced =
    if i >= n then ()
    else
      match s.[i] with
      | '\\' when i + 1 < n && s.[i + 1] = '\n' ->
          go (skip_spaces (i + 2)) spaced
      | (' ' | '\t' | '\n' | '\r') as _c ->
          if not spaced then Buffer.add_char b ' ';
          go (i + 1) true
      | c ->
          Buffer.add_char b c;
          go (i + 1) false
  in
  go 0 false;
  Buffer.contents b

type map_row = { invariant : string; spec : string; cell : string }

let read_map path =
  List.filter_map
    (fun line ->
      let t = String.trim line in
      if t = "" || t.[0] = '#' then None
      else
        match
          ( quoted_after line ":invariant \"",
            quoted_after line ":spec \"",
            quoted_after line ":cell \"" )
        with
        | Some invariant, Some spec, Some cell -> Some { invariant; spec; cell }
        | _ -> failf "malformed map row: %s" line)
    (source_lines path)

(* The span-interior tie at the drive layer. The supplied val composes
   a multi-line law whose sibling shares the law's end line, the line the
   quantifier sits on. The tie reads line and column, so exactly one closure
   span contains the refusal and the row survives; a line-only tie would see
   two closure spans on that line and fail the row closed. *)
let test_full_interior_line_supplied_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "interior_line_tie")
    with
    | Error error ->
        failf "the interior-line supplied row must survive: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let receipt = unbounded_receipt "supplied" in
        let rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "QL010 and QL011 carry the row" 2
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info))
          rows

(* The cross-file position check. The lib's unbounded law refuses
   the supplied drive; its quantifier's line and column coincide with the
   entry's supplied val span, and a second referenced val sits two lines
   down. The location binds only within the refusal's file, so the
   cross-file spans stay out of the match and the row survives; a
   file-blind or start-blind tie would double-match and fail the row
   closed. *)
let test_full_crossfile_position_no_double_match () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "crossfile_position")
    with
    | Error error ->
        failf "the cross-file supplied row must survive: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let receipt = unbounded_receipt "supplied" in
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.message = receipt
              && (f.Finding.check = Finding.QL010
                  || f.Finding.check = Finding.QL011))
            (findings_of result)
        in
        Alcotest.(check int) "QL010 and QL011 carry the row" 2
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info))
          rows

(* The supplied invariant lives in an imported module, and the
   entry declares a bounded name that shadows the leaf's imported unbounded
   law. The imported declaration's provenance resolves through its own import
   before the unit scope, so the refusal ties to the leaf and the supplied
   skip row survives on QL010 and QL011. *)
let test_full_shadow_own_decl_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "shadow_own_entry")
    with
    | Error error ->
        failf "the shadowed supplied row must survive: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "the shadowed supplied run exits 1" 1
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "supplied" in
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.message = receipt
              && (f.Finding.check = Finding.QL010
                  || f.Finding.check = Finding.QL011))
            (findings_of result)
        in
        Alcotest.(check int) "QL010 and QL011 carry the row" 2
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info))
          rows

let test_full_shadow_sibling_import_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "shadow_sib_entry")
    with
    | Error error ->
        failf "the sibling-shadowed supplied row must survive: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "the sibling-shadowed supplied run exits 1" 1
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "supplied" in
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.message = receipt
              && (f.Finding.check = Finding.QL010
                  || f.Finding.check = Finding.QL011))
            (findings_of result)
        in
        Alcotest.(check int) "QL010 and QL011 carry the row" 2
          (List.length rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "info severity" true
              (f.Finding.severity = Finding.Info))
          rows

(* The Int unbounded quantifier. The per-observation accounting
   reads Nat and Int alike, so a second unbounded observation whose own body
   carries the Int quantifier takes its own named skip row through the
   accounting fallback, even though the first observation's Nat refusal
   refuses every drive. *)
let test_full_int_second_unbounded_skip_rows () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "int_second_unbounded")
    with
    | Error error ->
        failf "the Int unbounded observation must take its skip row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "the Int-unbounded run exits 0" 0
          result.Lint.report.Report.exit_code;
        check_has_substring "the receipt is printed"
          (unbounded_receipt "obs") result.Lint.human;
        check_has_substring "the Int receipt is printed"
          (unbounded_receipt "obsLaw") result.Lint.human;
        let findings = findings_of result in
        List.iter
          (fun name ->
           let rows =
             List.filter
               (fun (f : Finding.finding) ->
                 f.Finding.message = unbounded_receipt name)
               findings
           in
           Alcotest.(check int) ("one exact receipt row for " ^ name) 1
             (List.length rows);
           List.iter
             (fun (f : Finding.finding) ->
               Alcotest.(check bool) "info severity" true
                 (f.Finding.severity = Finding.Info))
             rows)
          [ "obs"; "obsLaw" ]

(* The init-layer tie is shape-independent. The declared
   observation is the one unit observation span that contains the refusal
   location, never the excerpt line that quotes the header. Each shape takes
   its named init skip row and proceeds to the drives. *)
let check_init_skip_shape label fixture name =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path fixture)
    with
    | Error error ->
        failf "%s: the init skip row must survive: %s" label
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) (label ^ ": the run exits 0") 0
          result.Lint.report.Report.exit_code;
        let findings = findings_of result in
        let receipt = init_observation_receipt name in
        let init_rows =
          List.filter
            (fun (f : Finding.finding) -> f.Finding.message = receipt)
            findings
        in
        Alcotest.(check int)
          (label ^ ": the init receipt is on QL007 and QL010") 2
          (List.length init_rows);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) (label ^ ": the init skip row is info") true
              (f.Finding.severity = Finding.Info))
          init_rows;
        Alcotest.(check bool) (label ^ ": QL007 carries the init receipt") true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL007 && f.Finding.message = receipt)
             init_rows);
        Alcotest.(check bool)
          (label ^ ": the observation row is on QL004") true
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.check = Finding.QL004
               && f.Finding.severity = Finding.Info
               && f.Finding.message = unbounded_receipt name)
             findings)

let test_full_init_multiline_observation_skip () =
  check_init_skip_shape "init multiline" "init_multiline_observation" "slow"

let test_full_init_annotated_observation_skip () =
  check_init_skip_shape "init annotated" "init_annotated_observation" "typed"

let test_full_init_shared_line_observation_skip () =
  check_init_skip_shape "init shared line" "init_shared_line_observation" "slow"

(* The imported multi-line observation: the refusal cites the imported
   declaration's quantifier line in the same file. The unit observation span
   ties it to `slow`, so the entry module takes its init skip receipt. The
   library module has no init action and keeps its own QL007 failure. *)
let test_full_init_imported_multiline_skip () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "init_imported_multiline")
    with
    | Error error ->
        failf "the imported observation init skip must survive: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        let findings = findings_of result in
        let receipt = init_observation_receipt "slow" in
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.message = receipt
              && (f.Finding.check = Finding.QL007
                  || f.Finding.check = Finding.QL010))
            findings
        in
        Alcotest.(check bool)
          "the entry module's init receipt is on QL007 and QL010" true
          (List.length rows = 2);
        List.iter
          (fun (f : Finding.finding) ->
            Alcotest.(check bool) "the init skip row is info" true
              (f.Finding.severity = Finding.Info))
          rows

(* The accounting scan follows the declaration's provenance. The
   second observation's infinite domain arrives through a pure val alias (or
   a parameterised pure def), so both unbounded observations take their own
   named skip row. *)
let check_two_observation_accounting label fixture names =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path fixture)
    with
    | Error error ->
        failf "%s: both observations must take their skip row: %s" label
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) (label ^ ": the run exits 0") 0
          result.Lint.report.Report.exit_code;
        let findings = findings_of result in
        List.iter
          (fun name ->
            let rows =
              List.filter
                (fun (f : Finding.finding) ->
                  f.Finding.check = Finding.QL004
                  && f.Finding.message = unbounded_receipt name)
                findings
            in
            Alcotest.(check int)
              (label ^ ": one exact receipt row for " ^ name) 1
              (List.length rows);
            List.iter
              (fun (f : Finding.finding) ->
                Alcotest.(check bool) (label ^ ": info severity") true
                  (f.Finding.severity = Finding.Info))
              rows)
          names

let test_full_alias_domain_second_unbounded_skip_rows () =
  check_two_observation_accounting "alias domain" "obs_alias_second"
    [ "obs"; "obsLaw" ]

let test_full_param_domain_second_unbounded_skip_rows () =
  check_two_observation_accounting "parameterised domain" "obs_param_second"
    [ "obs"; "obsDef" ]

(* The two-span tie. The multi-line law's leaked end
   column extends into the cap extent, so the QNT501 refusal location lies
   inside two candidate spans. The count law (exactly one span) fails closed:
   no skip row and the run keeps its failure. This cell pins the tie-count
   branch and kills the `= 1` to `>= 1` mutant. *)
(* The computed-span basis re-derivation: the prior val's leaked
   extent no longer counts, so the supplied tie sees exactly one span (cap)
   and awards the row. The fail-closed ambiguity law stays in the code for
   real overlaps; no sibling construction produces one. *)
let test_full_overlap_supplied_row_survives_leak () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "overlap_two_span")
    with
    | Error error ->
        failf "the supplied drive must award its row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "the run exits 0" 0
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "supplied" in
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.severity = Finding.Info
              && f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "one exact QL010 receipt row for supplied" 1
          (List.length rows)

let test_full_overlap_accounting_row_survives_leak () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "overlap_vals_two_span")
    with
    | Error error ->
        failf "the accounting tie must award its row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "the run exits 0" 0
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "supplied" in
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL004
              && f.Finding.severity = Finding.Info
              && f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "one exact QL004 receipt row for supplied" 1
          (List.length rows);
        Alcotest.(check bool)
          "the ambiguity is not stated at a single real span" false
          (has_substring result.Lint.human "two candidate spans")

(* The computed-span basis: a witness val declared before an
   unbounded observation takes no skip row through its leaked extent. The
   drive is refused by the observation's own quantifier, the val's real span
   does not contain the refusal location, the scan finds the val bounded, and
   the run keeps its failure. *)
let test_full_leak_extent_takes_no_skip_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "init_leak_extent_val")
    with
    | Ok result ->
        failf
          "the leaked-extent certification must fail closed: exit=%d human=%s"
          result.Lint.report.Report.exit_code result.Lint.human
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the vetoed witness drive is named" "pad" text;
        check_has_substring "the refusal is the QNT501 non-enumerable one"
          "QNT501" text;
        check_has_substring
          "the run keeps its failure (the refused-by-another clause)"
          "did not execute" text;
        Alcotest.(check bool)
          "the leaked extent certifies no skip row" false
          (has_substring text (unbounded_receipt "pad"))

(* The control for the computed-span basis: the same witness val declared
   after the unbounded observation, so no span arithmetic is involved at all.
   The veto keeps the failure. This cell also pins the zero-span branch of
   the tie-count law against the counts-at-least-one mutant. *)
let test_full_val_after_veto_keeps_failure () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "val_after_veto")
    with
    | Ok result ->
        failf "the vetoed witness drive must keep the failure: exit=%d human=%s"
          result.Lint.report.Report.exit_code result.Lint.human
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the vetoed witness drive is named" "pad" text;
        check_has_substring "the refusal is the QNT501 non-enumerable one"
          "QNT501" text

(* A bounded observation neighbour declared before the unbounded one: its
   drive is vetoed by the unbounded observation's auto-check and the run
   keeps its failure. *)
let test_full_bounded_obs_neighbour_veto () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "init_bounded_neighbour")
    with
    | Ok result ->
        failf "the bounded neighbour's drive must keep the failure: exit=%d" result.Lint.report.Report.exit_code
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the vetoed neighbour drive is named" "quick" text;
        check_has_substring "the refusal is the QNT501 non-enumerable one"
          "QNT501" text

(* The tie-count law awards at exactly one closure span even when a
   geo-overlapping neighbour stands outside the closure: supplied composes
   cap only, so the prior val's span never enters the count. *)
let test_full_tie_resolves_at_one_span () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "tie_resolves_one_span")
    with
    | Error error ->
        failf "the resolved tie must award its rows: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "the run exits 0" 0
          result.Lint.report.Report.exit_code;
        let findings = findings_of result in
        List.iter
          (fun name ->
            let rows =
              List.filter
                (fun (f : Finding.finding) ->
                  f.Finding.check = Finding.QL004
                  && f.Finding.message = unbounded_receipt name)
                findings
            in
            Alcotest.(check int)
              (name ^ ": one exact receipt row") 1 (List.length rows))
          [ "cap"; "supplied" ];
        Alcotest.(check bool)
          "the outside neighbour takes no row" false
          (List.exists
             (fun (f : Finding.finding) ->
               f.Finding.message = unbounded_receipt "law")
             findings);
        Alcotest.(check bool)
          "the ambiguity is not stated at a single real span" false
          (has_substring result.Lint.human "two candidate spans")

(* The maximal leak geometry (the prior val's leaked end column lands
   strictly inside the cap extent, not at its boundary): on the computed-span
   basis the leak counts for nothing and the tie awards at exactly one real
   span. *)
let test_full_overlap_max_awards_on_computed_spans () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail }
        { full_config with Lint.invariants = [ "supplied" ] }
        (fixture_path "overlap_max_two_span")
    with
    | Error error ->
        failf "the maximal-leak supplied drive must award its row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "the run exits 0" 0
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "supplied" in
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL010
              && f.Finding.severity = Finding.Info
              && f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int) "one exact QL010 receipt row for supplied" 1
          (List.length rows)

(* The env-bound chain of the unbounded-quantifier scan terminates: a call
   whose argument name matches a callee parameter is a bounded call through
   the module val, the scan reports not-unbounded, and the vetoed drive keeps
   its failure. Before the cycle guard the scan looped forever. *)
let test_full_env_cycle_scan_terminates () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "param_shadow_bounded_val")
    with
    | Ok result ->
        failf "the shadowed-parameter drive must keep the failure: exit=%d" result.Lint.report.Report.exit_code
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the vetoed drive is named" "obsBnd" text;
        check_has_substring "the refusal is the QNT501 non-enumerable one"
          "QNT501" text

 (* A genuine unbounded observation reached through two mutually-named
   swapped parameters keeps its accounting row: the env chain resolves per
   path, so the swap resolves to its real declaration. *)
 let test_full_swapped_param_accounting_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "accounting_swap_chain")
    with
    | Error error ->
        failf "the swapped-parameter accounting drive must award its row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "the run exits 0" 0
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "obsSwap" in
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL004
              && f.Finding.severity = Finding.Info
              && f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int)
          "one exact QL004 receipt row for obsSwap" 1 (List.length rows)

 (* The no-swap control: the same helper called with concrete arguments and
   no swap keeps its accounting row. *)
 let test_full_noswap_accounting_control () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "accounting_noswap_control")
    with
    | Error error ->
        failf "the no-swap accounting control must award its row: %s"
          (Analysis.describe ~quint_path:"quint" error)
    | Ok result ->
        Alcotest.(check int) "the run exits 0" 0
          result.Lint.report.Report.exit_code;
        let receipt = unbounded_receipt "obsSwap" in
        let rows =
          List.filter
            (fun (f : Finding.finding) ->
              f.Finding.check = Finding.QL004
              && f.Finding.severity = Finding.Info
              && f.Finding.message = receipt)
            (findings_of result)
        in
        Alcotest.(check int)
          "one exact QL004 receipt row for obsSwap" 1 (List.length rows)

 (* A true parameter cycle with no alternative resolution terminates and
   drops the accounting row: the abort drops the path, not the lookup. *)
 let test_full_true_cycle_drops_accounting_row () =
  if not (quint_available ()) || not (suite_drive_034 ()) then Alcotest.skip ()
  else
    match
      Lint.run_full { Lint.quint = None; threshold = `Fail } full_config
        (fixture_path "accounting_true_cycle")
    with
    | Ok result ->
        failf "the true-cycle drive must keep the failure: exit=%d"
          result.Lint.report.Report.exit_code
    | Error error ->
        let text = Analysis.describe ~quint_path:"quint" error in
        check_has_substring "the vetoed cycle drive is named" "obsCycle" text;
        check_has_substring "the refusal is the QNT501 non-enumerable one"
          "QNT501" text;
        Alcotest.(check bool)
          "the true cycle awards no accounting row" false
          (has_substring text (unbounded_receipt "obsCycle"))

(* The sync map is data, checked against both authorities: the .qnt files
   for the invariant set, the registered suite for the cell names. A row
   that drifts fails here and names the row. *)
let test_spec_cell_map_mirror () =
  let map = read_map spec_cell_map_path in
  let cells = suite_cell_names test_source_path in
  List.iter
    (fun (spec, path) ->
      List.iter
        (fun invariant ->
          if
            not
              (List.exists
                 (fun (r : map_row) ->
                   r.invariant = invariant && r.spec = spec)
                 map)
          then
            failf "%s: invariant %s has no row in docs/spec-cell-map.jdn" spec
              invariant)
        (invariant_names path))
    spec_files;
  List.iter
    (fun (r : map_row) ->
      if not (List.mem r.cell cells) then
        failf "map row %s: cell %S is not registered in the suite" r.invariant
          r.cell;
      if not (has_substring r.cell r.invariant) then
        failf "map row %s: cell %S does not carry the invariant name"
          r.invariant r.cell;
      match List.assoc_opt r.spec spec_files with
      | None -> failf "map row %s: unknown spec %s" r.invariant r.spec
      | Some path ->
          if not (List.mem r.invariant (invariant_names path)) then
            failf "map row names invariant %s, absent from %s" r.invariant
              r.spec)
    map

let numbered_section path start_marker end_marker =
  let rec go i inside acc = function
    | [] -> List.rev acc
    | line :: rest ->
        if (not inside) && has_substring line start_marker then
          go (i + 1) true acc rest
        else if inside && has_substring line end_marker then List.rev acc
        else if inside then go (i + 1) true ((i, line) :: acc) rest
        else go (i + 1) false acc rest
  in
  go 1 false [] (source_lines path)

let dash_options line =
  let n = String.length line in
  let rec go i acc =
    if i + 1 >= n then List.rev acc
    else if line.[i] = '-' && line.[i + 1] = '-' then begin
      let j = ref (i + 2) in
      while
        !j < n
        &&
        (let c = line.[!j] in
         (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '-')
      do
        incr j
      done;
      if !j > i + 2 then go !j (String.sub line (i + 2) (!j - i - 2) :: acc)
      else go (i + 2) acc
    end
    else go (i + 1) acc
  in
  go 0 []

let contract_causes =
  [
    "usage error";
    "missing quint";
    "non-ASCII input";
    "parse failure";
    "typed decode failure";
    "a run that did not execute";
    "internal error";
  ]

(* README versus implementation: catalogue ids, the exit contract and the
   option set. Failures name the artefact and the line. *)
let test_readme_sync () =
  let readme = readme_path in
  let implemented = List.map Finding.string_of_check Finding.all_checks in
  let catalogue =
    numbered_section readme "## The check catalogue" "## Scope limits"
  in
  let table_ids =
    List.filter_map
      (fun (line_no, line) ->
        let t = String.trim line in
        if String.length t > 0 && t.[0] = '|' then
          let cells =
            String.split_on_char '|' t
            |> List.map String.trim
            |> List.filter (fun s -> s <> "")
          in
          match cells with
          | id :: _
            when String.length id = 5
                 && (String.sub id 0 2 = "QL" || String.sub id 0 2 = "QP") ->
              Some (line_no, id)
          | _ -> None
        else None)
      catalogue
  in
  List.iter
    (fun (line_no, id) ->
      if not (List.mem id implemented) then
        failf "README.md:%d: catalogue id %s is not implemented (lib/finding.ml)"
          line_no id)
    table_ids;
  List.iter
    (fun id ->
      if not (List.exists (fun (_, line) -> has_substring line id) catalogue)
      then
        failf
          "README.md: implemented id %s is not documented in the check catalogue"
          id)
    implemented;
  let exit_section =
    numbered_section readme "### Exit codes" "### Machine-readable output"
  in
  let exit_meaning code =
    List.find_map
      (fun (line_no, line) ->
        let cells =
          String.split_on_char '|' line
          |> List.map String.trim
          |> List.filter (fun s -> s <> "")
        in
        match cells with
        | c :: meaning :: _ when c = code -> Some (line_no, meaning)
        | _ -> None)
      exit_section
  in
  List.iter
    (fun (code, needle) ->
      match exit_meaning code with
      | None -> failf "README.md: exit-code row %s is missing" code
      | Some (line_no, meaning) ->
          if not (has_substring meaning needle) then
            failf "README.md:%d: exit %s row does not state %S" line_no code
              needle)
    [ ("0", "threshold"); ("1", "threshold") ];
  (match exit_meaning "2" with
  | None -> failf "README.md: exit-code row 2 is missing"
  | Some (line_no, meaning) ->
      List.iter
        (fun cause ->
          if not (has_substring meaning cause) then
            failf "README.md:%d: exit 2 row does not state %S" line_no cause)
        contract_causes);
  List.iter
    (fun (line_no, line) ->
      if
        has_substring line "123" || has_substring line "124"
        || has_substring line "125"
      then
        failf "README.md:%d: exit table carries a cmdliner default code" line_no)
    exit_section;
  let cli = normalise_ws (read_file cli_source_path) in
  List.iter
    (fun cause ->
      if not (has_substring cli cause) then
        failf "bin/quint_audit_cli.ml: exit contract does not state %S" cause)
    contract_causes;
  List.iter
    (fun (line_no, line) ->
      List.iter
        (fun option ->
          if not (has_substring cli ("\"" ^ option ^ "\"")) then
            failf
              "README.md:%d: option --%s is not defined in bin/quint_audit_cli.ml"
              line_no option)
        (dash_options line))
    (numbered_section readme "## Usage" "### Exit codes")

(* Composite spec invariants: the component cells, joined. *)
let test_spec_i_source_map_contract () =
  test_decode_main_span_past_own_source ();
  test_decode_imported_span_past_main_length ();
  test_decode_imported_span_past_own_source ();
  test_decode_imported_span_in_both_ranges ();
  test_decode_span_refusal_set ();
  test_decode_module_brace ();
  test_decode_module_imported_brace ();
  test_decode_module_wrong_source_brace ()

let test_spec_i_decl_kind_report_contract () =
  test_decode_import_declaration ();
  test_decode_instance_declaration ();
  test_decode_assume_declaration ();
  test_declaration_const_is_nonsubject ();
  test_declaration_def_is_subject ();
  test_decode_future_declaration ();
  test_decode_known_kind_decodes ();
  if quint_available () then begin
    test_full_junk_value_itf_evidence ();
    test_full_shell_state_itf_evidence ();
    test_full_refused_state_disclosed ()
  end

let test_spec_i_contract () =
  test_spec_i_source_map_contract ();
  test_spec_i_decl_kind_report_contract ()

(* ---------- surface-enumeration generator ---------- *)

let sf_tab = String.make 1 '\t'
let sf_join cols = String.concat sf_tab cols

let sf_find_sub_from text needle start =
  let n = String.length text and m = String.length needle in
  let rec go i =
    if i + m > n then None
    else if String.sub text i m = needle then Some i
    else go (i + 1)
  in
  if m = 0 then Some start else go (max 0 start)

let sf_find_sub text needle = sf_find_sub_from text needle 0

let sf_find_all text needle =
  let n = String.length text and m = String.length needle in
  let rec go i acc =
    if i + m > n then List.rev acc
    else if String.sub text i m = needle then go (i + m) (i :: acc)
    else go (i + 1) acc
  in
  if m = 0 then [] else go 0 []

type sf_literal = { sf_start : int; sf_end : int; sf_raw : string }

let sf_string_literals text =
  let n = String.length text in
  let lits = ref [] in
  let rec scan i comment_depth =
    if i >= n then ()
    else if comment_depth > 0 then
      if i + 1 < n && text.[i] = '(' && text.[i + 1] = '*' then
        scan (i + 2) (comment_depth + 1)
      else if i + 1 < n && text.[i] = '*' && text.[i + 1] = ')' then
        scan (i + 2) (comment_depth - 1)
      else scan (i + 1) comment_depth
    else if i + 1 < n && text.[i] = '(' && text.[i + 1] = '*' then
      scan (i + 2) 1
    else if text.[i] = '"' then begin
      let j = ref (i + 1) in
      while !j < n && text.[!j] <> '"' do
        if text.[!j] = '\\' && !j + 1 < n then j := !j + 2 else incr j
      done;
      let stop = min !j n in
      let raw = String.sub text (i + 1) (stop - i - 1) in
      lits := { sf_start = i; sf_end = min (stop + 1) n; sf_raw = raw } :: !lits;
      scan (stop + 1) 0
    end
    else if text.[i] = '\'' then
      if i + 2 < n && text.[i + 1] <> '\\' && text.[i + 2] = '\'' then
        scan (i + 3) 0
      else if i + 3 < n && text.[i + 1] = '\\' && text.[i + 3] = '\'' then
        scan (i + 4) 0
      else scan (i + 1) 0
    else scan (i + 1) comment_depth
  in
  scan 0 0;
  List.rev !lits

let sf_sanitize s =
  let b = Buffer.create (String.length s) in
  String.iter
    (fun c ->
      match c with
      | '\t' -> Buffer.add_string b "\\t"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | c -> Buffer.add_char b c)
    s;
  Buffer.contents b

let sf_squash s = sf_sanitize (String.trim (normalise_ws s))

let sf_top_level_name line =
  let n = String.length line in
  let drop prefix =
    let m = String.length prefix in
    if n >= m && String.sub line 0 m = prefix then
      Some (String.sub line m (n - m))
    else None
  in
  let rest =
    match drop "let rec " with
    | Some r -> Some r
    | None -> (
        match drop "let " with
        | Some r -> Some r
        | None -> ( match drop "and " with Some r -> Some r | None -> None))
  in
  match rest with
  | None -> None
  | Some r ->
      let r = String.trim r in
      let len = ref 0 in
      while
        !len < String.length r
        &&
        let c = r.[!len] in
        (c >= 'a' && c <= 'z')
        || (c >= 'A' && c <= 'Z')
        || (c >= '0' && c <= '9')
        || c = '_' || c = '\''
      do
        incr len
      done;
      if !len = 0 then None else Some (String.sub r 0 !len)

let sf_top_level_start line =
  String.length line > 0 && line.[0] <> ' ' && line.[0] <> '\t'

let sf_lines_with_offsets text =
  let n = String.length text in
  let rec go i start acc =
    if i >= n then
      if start < n then
        List.rev ((start, String.sub text start (n - start)) :: acc)
      else List.rev acc
    else if text.[i] = '\n' then
      go (i + 1) (i + 1) ((start, String.sub text start (i - start)) :: acc)
    else go (i + 1) start acc
  in
  go 0 0 []

let sf_block_named text name =
  let lines = sf_lines_with_offsets text in
  let rec find = function
    | [] -> ""
    | (off, line) :: rest -> (
        match sf_top_level_name line with
        | Some nm when nm = name ->
            let rec find_end = function
              | [] -> String.length text
              | (o, l) :: more ->
                  if sf_top_level_start l then o else find_end more
            in
            let end_off = find_end rest in
            String.sub text off (end_off - off)
        | _ -> find rest)
  in
  find lines

let sf_top_level_blocks text =
  let lines = sf_lines_with_offsets text in
  let starts =
    List.filter_map
      (fun (off, line) ->
        if sf_top_level_start line then
          match sf_top_level_name line with
          | Some name -> Some (off, name)
          | None -> Some (off, "")
        else None)
      lines
  in
  let rec build = function
    | [] -> []
    | (off, name) :: rest ->
        let end_off =
          match rest with (o, _) :: _ -> o | [] -> String.length text
        in
        let block = String.sub text off (end_off - off) in
        (name, block) :: build rest
  in
  build starts

let sf_function_at text offset =
  let prefix = String.sub text 0 (min offset (String.length text)) in
  let lines = List.rev (String.split_on_char '\n' prefix) in
  let rec go = function
    | [] -> "top"
    | line :: rest -> (
        match sf_top_level_name line with
        | Some n -> n
        | None -> go rest)
  in
  go lines

let sf_match_close text start open_c close_c =
  let n = String.length text in
  let rec skip_string j =
    if j >= n then n
    else if text.[j] = '\\' && j + 1 < n then skip_string (j + 2)
    else if text.[j] = '"' then j + 1
    else skip_string (j + 1)
  in
  let rec go i depth comment =
    if i >= n then n - 1
    else if comment > 0 then
      if i + 1 < n && text.[i] = '(' && text.[i + 1] = '*' then
        go (i + 2) depth (comment + 1)
      else if i + 1 < n && text.[i] = '*' && text.[i + 1] = ')' then
        go (i + 2) depth (comment - 1)
      else go (i + 1) depth comment
    else if i + 1 < n && text.[i] = '(' && text.[i + 1] = '*' then
      go (i + 2) depth 1
    else if text.[i] = '"' then go (skip_string (i + 1)) depth 0
    else if text.[i] = open_c then go (i + 1) (depth + 1) 0
    else if text.[i] = close_c then
      if depth = 1 then i else go (i + 1) (depth - 1) 0
    else go (i + 1) depth 0
  in
  go (start + 1) 1 0

let sf_split_semis text =
  let n = String.length text in
  let items = ref [] and buf = Buffer.create 64 in
  let depth = ref 0 and comment = ref 0 in
  let flush () =
    items := Buffer.contents buf :: !items;
    Buffer.clear buf
  in
  let rec skip_string j =
    if j >= n then n
    else if text.[j] = '\\' && j + 1 < n then skip_string (j + 2)
    else if text.[j] = '"' then j + 1
    else skip_string (j + 1)
  in
  let rec go i =
    if i >= n then ()
    else if !comment > 0 then
      if i + 1 < n && text.[i] = '(' && text.[i + 1] = '*' then begin
        incr comment;
        go (i + 2)
      end
      else if i + 1 < n && text.[i] = '*' && text.[i + 1] = ')' then begin
        decr comment;
        go (i + 2)
      end
      else go (i + 1)
    else if i + 1 < n && text.[i] = '(' && text.[i + 1] = '*' then begin
      comment := 1;
      go (i + 2)
    end
    else if text.[i] = '"' then begin
      let j = skip_string (i + 1) in
      Buffer.add_string buf (String.sub text i (j - i));
      go j
    end
    else if text.[i] = ';' && !depth = 0 then begin
      flush ();
      go (i + 1)
    end
    else begin
      (match text.[i] with
      | '(' | '[' | '{' -> incr depth
      | ')' | ']' | '}' -> if !depth > 0 then decr depth
      | _ -> ());
      Buffer.add_char buf text.[i];
      go (i + 1)
    end
  in
  go 0;
  flush ();
  List.rev !items

let sf_assoc_keys text =
  let keys =
    List.filter_map
      (fun raw ->
        let t = String.trim raw in
        if String.length t = 0 then None
        else
          let t =
            if t.[0] = '(' then String.sub t 1 (String.length t - 1) else t
          in
          let t = String.trim t in
          if String.length t = 0 || t.[0] <> '"' then None
          else
            match sf_string_literals t with
            | l :: _ when l.sf_start = 0 -> Some l.sf_raw
            | _ -> None)
      (sf_split_semis text)
  in
  keys

let sf_first_assoc_list block =
  match sf_find_sub block "`Assoc" with
  | None -> ""
  | Some a -> (
      match sf_find_sub_from block "[" a with
      | None -> ""
      | Some l ->
          let r = sf_match_close block l '[' ']' in
          if r > l then String.sub block (l + 1) (r - l - 1) else "")

let sf_assoc_key_lists block =
  let rec go from acc =
    match sf_find_sub_from block "`Assoc" from with
    | None -> List.rev acc
    | Some a -> (
        match sf_find_sub_from block "[" a with
        | None -> List.rev acc
        | Some l ->
            let r = sf_match_close block l '[' ']' in
            let keys =
              if r > l then
                sf_assoc_keys (String.sub block (l + 1) (r - l - 1))
              else []
            in
            go (max (a + 1) (r + 1)) (keys :: acc))
  in
  go 0 []

let sf_let_unit_block text =
  match sf_find_sub text "let () =" with
  | None -> ""
  | Some i -> String.sub text i (String.length text - i)

let sf_assoc_list_after block key =
  match sf_find_sub block ("\"" ^ key ^ "\"") with
  | None -> ""
  | Some k -> (
      match sf_find_sub_from block "`Assoc" k with
      | None -> ""
      | Some a -> (
          match sf_find_sub_from block "[" a with
          | None -> ""
          | Some l ->
              let r = sf_match_close block l '[' ']' in
              if r > l then String.sub block (l + 1) (r - l - 1) else ""))

let sf_line_with block needle =
  match
    List.find_opt (fun l -> has_substring l needle)
      (String.split_on_char '\n' block)
  with
  | Some l -> sf_squash l
  | None -> "<missing>"

let sf_all_lines_with block needle =
  List.filter (fun l -> has_substring l needle)
    (String.split_on_char '\n' block)

let sf_check_ids s =
  let n = String.length s in
  let is_digit c = c >= '0' && c <= '9' in
  let ident c =
    (c >= 'a' && c <= 'z')
    || (c >= 'A' && c <= 'Z')
    || (c >= '0' && c <= '9')
    || c = '_' || c = '\''
  in
  let rec go i acc =
    if i + 5 > n then List.rev acc
    else
      let p = String.sub s i 2 in
      if
        (p = "QL" || p = "QP")
        && is_digit s.[i + 2] && is_digit s.[i + 3] && is_digit s.[i + 4]
        && (i = 0 || not (ident s.[i - 1]))
        && (i + 5 >= n || not (ident s.[i + 5]))
      then go (i + 5) (String.sub s i 5 :: acc)
      else go (i + 1) acc
  in
  go 0 []

let sf_clauses block =
  let lines = String.split_on_char '\n' block in
  let arr = Array.of_list lines in
  let n = Array.length arr in
  let starts = ref [] in
  for i = 0 to n - 1 do
    let t = String.trim arr.(i) in
    if String.length t > 0 && t.[0] = '|' then starts := i :: !starts
  done;
  let starts = List.rev !starts in
  let rec build acc = function
    | [] -> List.rev acc
    | s :: rest ->
        let e = match rest with x :: _ -> x | [] -> n in
        let buf = Buffer.create 64 in
        for i = s to e - 1 do
          if i > s then Buffer.add_char buf '\n';
          Buffer.add_string buf arr.(i)
        done;
        build (Buffer.contents buf :: acc) rest
  in
  build [] starts

let sf_clause_parts clause =
  match sf_find_sub clause "->" with
  | None -> (clause, "")
  | Some i ->
      ( String.sub clause 0 i,
        String.sub clause (i + 2) (String.length clause - i - 2) )

let sf_first_literal text =
  match sf_string_literals text with l :: _ -> Some l.sf_raw | [] -> None

let sf_path_lib name = read_file (pick [ "../lib/" ^ name; "lib/" ^ name ])
let sf_path_bin name = read_file (pick [ "../bin/" ^ name; "bin/" ^ name ])

let sf_receipt_rows run_checks =
  let defs =
    [
      ("observation_skip_message", "observation-skip");
      ("init_observation_skip_message", "init-skip");
      ("action_coverage_skip_message", "action-coverage-skip");
    ]
  in
  List.filter_map
    (fun (fn, label) ->
      let block = sf_block_named run_checks fn in
      match sf_string_literals block with
      | l :: _ ->
          Some (sf_join [ "receipt-row"; "lib/run_checks.ml"; label; sf_sanitize l.sf_raw ])
      | [] -> None)
    defs

let sf_finding_site_rows file text =
  let callees = [ "decl_finding"; "module_finding"; "expr_finding"; "node_finding" ] in
  let sevs = [ "Fail"; "Warn"; "Info" ] in
  let raw = ref [] in
  let add_site pos callee id sev =
    raw := (pos, sf_function_at text pos, callee, id, sev) :: !raw
  in
  let parse_check_at win fstart =
    let id_start = fstart + 8 in
    if id_start + 5 <= String.length win then
      let id = String.sub win id_start 5 in
      if
        (String.sub id 0 2 = "QL" || String.sub id 0 2 = "QP")
        && String.for_all (fun c -> c >= '0' && c <= '9')
             (String.sub id 2 3)
      then
        match sf_find_sub_from win " Finding." (id_start + 5) with
        | None -> None
        | Some s ->
            let sev_start = s + 9 in
            List.find_map
              (fun sev ->
                if
                  sev_start + String.length sev <= String.length win
                  && String.sub win sev_start (String.length sev) = sev
                then Some (id, sev)
                else None)
              sevs
      else None
    else None
  in
  (* A callee call whose check id is not a literal (`... ctx check
     Finding.Warn`): the severity is still a literal, so emit a dynamic-id
     row. The `skipped_notes` helper's emission site is this shape. *)
  let parse_dynamic_at win fstart =
    let sev_start = fstart + 8 in
    List.find_map
      (fun sev ->
        let len = String.length sev in
        if
          sev_start + len <= String.length win
          && String.sub win sev_start len = sev
          && (sev_start + len = String.length win
              ||
              let c = win.[sev_start + len] in
              not
                ((c >= 'a' && c <= 'z')
                || (c >= 'A' && c <= 'Z')
                || (c >= '0' && c <= '9')
                || c = '_'))
        then Some ("dynamic", sev)
        else None)
      sevs
  in
  let find_check win =
    let n = String.length win in
    let rec go i =
      if i + 8 > n then None
      else
        match sf_find_sub_from win "Finding." i with
        | None -> None
        | Some f -> (
            match parse_check_at win f with
            | Some _ as found -> found
            | None -> (
                match parse_dynamic_at win f with
                | Some _ as found -> found
                | None -> go (f + 8)))
    in
    go 0
  in
  List.iter
    (fun callee ->
      List.iter
        (fun pos ->
          let boundary =
            pos = 0
            ||
            let c = text.[pos - 1] in
            not
              ((c >= 'a' && c <= 'z')
              || (c >= 'A' && c <= 'Z')
              || (c >= '0' && c <= '9')
              || c = '_')
          in
          if boundary then
            let win_end = min (String.length text) (pos + 260) in
            let win = String.sub text pos (win_end - pos) in
            let win =
              match sf_find_sub win ";" with
              | Some c -> String.sub win 0 c
              | None -> win
            in
            match find_check win with
            | Some (id, sev) -> add_site pos callee id sev
            | None -> ())
        (sf_find_all text callee))
    callees;
  List.iter
    (fun pos ->
      let marker = "skipped_notes Finding." in
      let id_start = pos + String.length marker in
      if id_start + 5 <= String.length text then
        let id = String.sub text id_start 5 in
        if String.sub id 0 2 = "QL" || String.sub id 0 2 = "QP" then
          add_site pos "skipped_notes" id "dynamic")
    (sf_find_all text "skipped_notes Finding.");
  let sorted =
    List.sort (fun (a, _, _, _, _) (b, _, _, _, _) -> compare a b) !raw
  in
  let counters = Hashtbl.create 16 in
  List.map
    (fun (_pos, fn, callee, id, sev) ->
      let n =
        1 + (match Hashtbl.find_opt counters fn with Some k -> k | None -> 0)
      in
      Hashtbl.replace counters fn n;
      sf_join
        [
          "ql-result-row";
          file;
          fn;
          "#" ^ string_of_int n;
          callee;
          id;
          sev;
        ])
    sorted

let sf_literal_rows file text =
  let counters = Hashtbl.create 16 in
  List.map
    (fun (l : sf_literal) ->
      let fn = sf_function_at text l.sf_start in
      let n =
        1 + (match Hashtbl.find_opt counters fn with Some k -> k | None -> 0)
      in
      Hashtbl.replace counters fn n;
      sf_join
        [ "ql-message"; file; fn; "#" ^ string_of_int n; sf_sanitize l.sf_raw ])
    (sf_string_literals text)

let sf_finding_map_rows text =
  let all_block = sf_block_named text "all_checks" in
  let ids = sf_check_ids all_block in
  let map_of_block name =
    let tbl = Hashtbl.create 16 in
    List.iter
      (fun clause ->
        let lhs, rhs = sf_clause_parts clause in
        match sf_first_literal rhs with
        | None -> ()
        | Some lit ->
            List.iter (fun id -> Hashtbl.replace tbl id lit) (sf_check_ids lhs))
      (sf_clauses (sf_block_named text name));
    tbl
  in
  let names = map_of_block "check_name" in
  let strings = map_of_block "string_of_check" in
  let mode_ctor =
    let tbl = Hashtbl.create 8 in
    List.iter
      (fun clause ->
        let lhs, rhs = sf_clause_parts clause in
        match sf_first_literal rhs with
        | None -> ()
        | Some lit ->
            let ctor = String.trim lhs in
            let ctor =
              if String.length ctor > 0 && ctor.[0] = '|' then
                String.trim (String.sub ctor 1 (String.length ctor - 1))
              else ctor
            in
            if ctor <> "" && ctor.[0] <> '_' then Hashtbl.replace tbl ctor lit)
      (sf_clauses (sf_block_named text "string_of_mode"));
    tbl
  in
  let mode_of_check = Hashtbl.create 16 in
  List.iter
    (fun clause ->
      let lhs, rhs = sf_clause_parts clause in
      let ctor =
        let t = String.trim rhs in
        let len = ref 0 in
        while
          !len < String.length t
          &&
          let c = t.[!len] in
          (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
        do
          incr len
        done;
        String.sub t 0 !len
      in
      let mode =
        Option.value ~default:"<missing>" (Hashtbl.find_opt mode_ctor ctor)
      in
      List.iter (fun id -> Hashtbl.replace mode_of_check id mode) (sf_check_ids lhs))
    (sf_clauses (sf_block_named text "check_mode"));
  let lookup tbl id =
    Option.value ~default:"<missing>" (Hashtbl.find_opt tbl id)
  in
  let per_check =
    List.map
      (fun id ->
        sf_join
          [
            "check-row";
            "lib/finding.ml";
            id;
            "name=" ^ sf_sanitize (lookup names id);
            "mode=" ^ sf_sanitize (lookup mode_of_check id);
            "string=" ^ sf_sanitize (lookup strings id);
          ])
      ids
  in
  let severity_tbl = Hashtbl.create 4 in
  List.iter
    (fun clause ->
      let lhs, rhs = sf_clause_parts clause in
      match sf_first_literal rhs with
      | None -> ()
      | Some lit ->
          let ctor = String.trim lhs in
          let ctor =
            if String.length ctor > 0 && ctor.[0] = '|' then
              String.trim (String.sub ctor 1 (String.length ctor - 1))
            else ctor
          in
          if ctor <> "" && ctor.[0] <> '_' then Hashtbl.replace severity_tbl ctor lit)
    (sf_clauses (sf_block_named text "string_of_severity"));
  let sev_order = [ "Fail"; "Warn"; "Info" ] in
  per_check
  @ [
      sf_join
        [
          "check-row";
          "lib/finding.ml";
          "all_checks";
          String.concat "," ids;
        ];
      sf_join
        [
          "check-row";
          "lib/finding.ml";
          "severity";
          String.concat ";"
            (List.map
               (fun c ->
                 c ^ "="
                 ^ Option.value ~default:"<missing>"
                     (Hashtbl.find_opt severity_tbl c))
               sev_order);
        ];
    ]

let sf_report_rows report =
  let rows = ref [] in
  let add fields = rows := sf_join ("report-row" :: "lib/report.ml" :: fields) :: !rows in
  let skipped = sf_block_named report "skipped_checks" in
  let run_list, else_list =
    match sf_find_sub skipped "if run_mode then" with
    | None -> ([], [])
    | Some i ->
        let after =
          String.sub skipped (i + String.length "if run_mode then")
            (String.length skipped - i - String.length "if run_mode then")
        in
        (match sf_find_sub after "else" with
        | None -> (sf_check_ids after, [])
        | Some e ->
            ( sf_check_ids (String.sub after 0 e),
              sf_check_ids
                (String.sub after (e + 4) (String.length after - e - 4)) ))
  in
  add
    [
      "skipped_checks";
      "run=" ^ String.concat "," run_list;
      "lint=" ^ String.concat "," else_list;
    ];
  let skip_default = ref "" in
  List.iter
    (fun clause ->
      let lhs, rhs = sf_clause_parts clause in
      let ids = sf_check_ids lhs in
      match sf_first_literal rhs with
      | None -> ()
      | Some lit -> (
          match ids with
          | [] -> skip_default := lit
          | _ ->
              List.iter
                (fun id -> add [ "skip-reason"; id; sf_sanitize lit ])
                ids))
    (sf_clauses (sf_block_named report "skip_reason"));
  add [ "skip-reason"; "default"; sf_sanitize !skip_default ];
  let status = sf_block_named report "string_of_status" in
  let statuses =
    List.filter_map
      (fun clause ->
        let lhs, rhs = sf_clause_parts clause in
        match sf_first_literal rhs with
        | None -> None
        | Some lit ->
            let ctor = String.trim lhs in
            let ctor =
              if String.length ctor > 0 && ctor.[0] = '|' then
                String.trim (String.sub ctor 1 (String.length ctor - 1))
              else ctor
            in
            if ctor = "" || ctor.[0] = '_' then None
            else Some (ctor ^ "=" ^ sf_sanitize lit))
      (sf_clauses status)
  in
  add [ "status"; String.concat ";" statuses ];
  let render = sf_block_named report "render_rows" in
  let section_rows = ref [] in
  let idx = ref 0 in
  let rec scan_sections from =
    match sf_find_sub_from render "render_section \"" from with
    | None -> ()
    | Some i -> (
        match sf_find_sub_from render "[" i with
        | None -> ()
        | Some l ->
            let r = sf_match_close render l '[' ']' in
            let marker_end = i + String.length "render_section " in
            let header = String.sub render marker_end (l - marker_end) in
            let title =
              match sf_first_literal header with Some t -> t | None -> ""
            in
            let ids =
              if r > l then sf_check_ids (String.sub render (l + 1) (r - l - 1))
              else []
            in
            incr idx;
            section_rows :=
              (string_of_int !idx, sf_sanitize title, String.concat "," ids)
              :: !section_rows;
            scan_sections (r + 1))
  in
  scan_sections 0;
  List.iter
    (fun (n, title, ids) -> add [ "section"; n; title; ids ])
    (List.rev !section_rows);
  List.rev !rows

let sf_json_rows report =
  let block = sf_block_named report "json" in
  let assoc_lists = sf_assoc_key_lists block in
  let top =
    match
      List.find_opt
        (fun ks -> List.mem "tool" ks && List.mem "exit" ks)
        assoc_lists
    with
    | Some ks -> ks
    | None -> []
  in
  let check_entry = sf_assoc_keys (sf_first_assoc_list block) in
  let summary =
    sf_assoc_keys (sf_assoc_list_after block "summary")
  in
  let dedup = sf_assoc_keys (sf_assoc_list_after block "dedup") in
  let field_ctx ctx keys =
    List.map
      (fun k -> sf_join [ "summary-field"; "lib/report.ml"; ctx; k ])
      keys
  in
  field_ctx "report" top @ field_ctx "check-entry" check_entry
  @ field_ctx "summary" summary @ field_ctx "dedup" dedup

let sf_cli_rows cli =
  let rows = ref [] in
  let add fields = rows := sf_join ("cli-flag" :: "bin/quint_audit_cli.ml" :: fields) :: !rows in
  let blocks = sf_top_level_blocks cli in
  let arg_block name =
    match List.assoc_opt name blocks with Some b -> b | None -> ""
  in
  let banner name = (String.length name > 4 && String.sub name (String.length name - 4) 4 = "_arg") in
  let flag_names block =
    match sf_find_sub block "run_int_arg" with
    | Some _ -> (
        match sf_string_literals block with l :: _ -> [ l.sf_raw ] | [] -> [])
    | None -> (
        match sf_find_sub block "info [" with
        | None -> []
        | Some i ->
            let l = i + String.length "info " in
            let r = sf_match_close block l '[' ']' in
            if r > l then
              List.map (fun (x : sf_literal) -> x.sf_raw)
                (sf_string_literals (String.sub block (l + 1) (r - l - 1)))
            else [])
  in
  let kind_of block =
    if has_substring block "required" && has_substring block "pos 0" then
      ("required-pos", "string", "pos=0")
    else if has_substring block "opt_all" then
      ("opt_all",
       (if has_substring block "string" then "string" else "<type>"),
       "default=[]")
    else if has_substring block "enum [" then
      let vals =
        match sf_find_sub block "enum [" with
        | None -> []
        | Some i ->
            let r = sf_match_close block (i + 5) '[' ']' in
            if r > i then
              List.map (fun (x : sf_literal) -> x.sf_raw)
                (sf_string_literals (String.sub block (i + 6) (r - i - 6)))
            else []
      in
      let ctor =
        let variants =
          sf_find_all block "`" |> List.filter_map (fun i ->
            let n = String.length block in
            let j = ref (i + 1) in
            while !j < n &&
              let c = block.[!j] in
              (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_'
            do incr j done;
            if !j > i + 1 then Some (i, String.sub block (i + 1) (!j - i - 1)) else None)
        in
        match
          List.find_opt
            (fun (_, v) ->
              List.exists
                (fun e -> String.lowercase_ascii e = String.lowercase_ascii v)
                vals)
            variants
        with
        | Some (_, v) -> String.lowercase_ascii v
        | None -> "<default>"
      in
      ("opt", "enum", "values=" ^ String.concat "," vals ^ ";default=" ^ ctor)
    else if has_substring block "opt (some string) None" then
      ("opt", "string", "default=none")
    else if has_substring block "opt float " then
      let def =
        match sf_find_sub block "opt float " with
        | None -> "<default>"
        | Some i ->
            let j = i + String.length "opt float " in
            let k = ref j in
            while !k < String.length block &&
              let c = block.[!k] in (c >= '0' && c <= '9') || c = '.'
            do incr k done;
            String.sub block j (!k - j)
      in
      ("opt", "float", "default=" ^ def)
    else if has_substring block "run_int_arg" then
      let def =
        match sf_string_literals block with
        | l1 :: l2 :: _ ->
            String.trim
              (String.sub block l1.sf_end (l2.sf_start - l1.sf_end))
        | _ -> "<default>"
      in
      ("opt", "int", "default=" ^ def)
    else if has_substring block "opt int " then
      let def =
        match sf_find_sub block "opt int " with
        | None -> "<default>"
        | Some i ->
            let j = i + String.length "opt int " in
            let k = ref j in
            while !k < String.length block &&
              let c = block.[!k] in (c >= '0' && c <= '9')
            do incr k done;
            String.sub block j (!k - j)
      in
      ("opt", "int", "default=" ^ def)
    else ("?", "?", "?")
  in
  List.iter
    (fun (name, block) ->
      if banner name && name <> "run_int_arg" then begin
        let flags = flag_names block in
        let kind, typ, rest = kind_of block in
        let flag_text =
          match flags with
          | [] -> "flags="
          | _ ->
              "flags="
              ^ String.concat "," (List.map (fun f -> "--" ^ f) flags)
        in
        add [ "arg"; name; flag_text; "kind=" ^ kind; "type=" ^ typ; rest ]
      end
      else if name = "quint_name" then begin
        match sf_string_literals block with
        | l :: _ -> add [ "quint-default"; sf_sanitize l.sf_raw ]
        | [] -> ()
      end)
    blocks;
  List.iter
    (fun (cmd_block, fn) ->
      let block = arg_block cmd_block in
      let args =
        match sf_find_sub block "Term.(" with
        | None -> []
        | Some i ->
            let r = sf_match_close block i '(' ')' in
            let term = if r > i then String.sub block i (r - i + 1) else block in
            (* split on '$' and take the following identifier *)
            let parts = String.split_on_char '$' term in
            (match parts with
            | _ :: rest ->
                List.filter_map
                  (fun part ->
                    let t = String.trim part in
                    let len = ref 0 in
                    while
                      !len < String.length t
                      &&
                      let c = t.[!len] in
                      (c >= 'a' && c <= 'z')
                      || (c >= 'A' && c <= 'Z')
                      || (c >= '0' && c <= '9')
                      || c = '_'
                    do incr len done;
                    if !len = 0 then None else Some (String.sub t 0 !len))
                  rest
            | [] -> [])
      in
      add [ "subcommand-terms"; cmd_block; fn; String.concat "," args ];
      let subname =
        match sf_find_sub block "Cmd.info \"" with
        | None -> ""
        | Some i -> (
            match sf_first_literal (String.sub block i (String.length block - i)) with
            | Some s -> s
            | None -> "")
      in
      add [ "subcommand-name"; cmd_block; subname ])
    [ ("lint_cmd", "lint"); ("full_cmd", "full") ];
  let unit_block = sf_let_unit_block cli in
  (match if unit_block = "" then None else Some unit_block with
  | None -> ()
  | Some b ->
      (match sf_find_sub b "Cmd.group info [" with
      | None -> ()
      | Some i ->
          let l = i + String.length "Cmd.group info " in
          let r = sf_match_close b l '[' ']' in
          if r > l then begin
            let inside = String.sub b (l + 1) (r - l - 1) in
            let names =
              String.split_on_char ';' inside
              |> List.map String.trim
              |> List.filter (fun s -> s <> "")
            in
            add [ "group"; String.concat "," names ]
          end);
      (match sf_find_sub b "Cmd.eval' ~term_err:" with
      | None -> ()
      | Some i ->
          let j = i + String.length "Cmd.eval' ~term_err:" in
          let k = ref j in
          while !k < String.length b && b.[!k] >= '0' && b.[!k] <= '9' do
            incr k
          done;
          add [ "term-err"; String.sub b j (!k - j) ]);
      (match sf_find_sub b "exit (contract_exit code)" with
      | Some _ -> add [ "main-exit"; "exit (contract_exit code)" ]
      | None -> ());
      let cname =
        match sf_find_sub b "Cmd.info \"" with
        | None -> ""
        | Some i -> (
            match sf_first_literal (String.sub b i (String.length b - i)) with
            | Some s -> s
            | None -> "")
      in
      add [ "command-name"; sf_sanitize cname ]);
  List.rev !rows

let sf_exit_rows () =
  let rows = ref [] in
  let add fields = rows := sf_join ("exit-path" :: fields) :: !rows in
  let cli = sf_path_bin "quint_audit_cli.ml" in
  List.iter
    (fun pos ->
      let marker = "Cmd.Exit.info " in
      let j = pos + String.length marker in
      let k = ref j in
      while !k < String.length cli && cli.[!k] >= '0' && cli.[!k] <= '9' do incr k done;
      if !k > j then
        add
          [
            "bin/quint_audit_cli.ml";
            "exit-contract";
            String.sub cli j (!k - j);
          ])
    (sf_find_all cli "Cmd.Exit.info ");
  let ce = sf_block_named cli "contract_exit" in
  let ce_body =
    match sf_find_sub ce "=" with
    | Some i -> sf_squash (String.sub ce (i + 1) (String.length ce - i - 1))
    | None -> sf_squash ce
  in
  add [ "bin/quint_audit_cli.ml"; "contract-exit"; ce_body ];
  List.iter
    (fun fn ->
      let block = sf_block_named cli fn in
      let ok =
        if has_substring block "Report.exit_code" then "exit_code" else "<missing>"
      in
      let err =
        match sf_find_sub block "| Error error ->" with
        | None -> "<missing>"
        | Some i ->
            let after =
              String.sub block i (String.length block - i)
              |> String.split_on_char '\n'
            in
            (match
               List.find_opt
                 (fun l ->
                   let t = String.trim l in
                   String.length t = 1 && t.[0] >= '0' && t.[0] <= '9')
                 after
             with
            | Some l -> String.trim l
            | None -> "<missing>")
      in
      add [ "bin/quint_audit_cli.ml"; fn; "ok=" ^ ok; "error=" ^ err ])
    [ "lint"; "full" ];
  let main = sf_let_unit_block cli in
  (match sf_find_sub main "Cmd.eval' ~term_err:" with
  | Some i ->
      let j = i + String.length "Cmd.eval' ~term_err:" in
      let k = ref j in
      while !k < String.length main && main.[!k] >= '0' && main.[!k] <= '9' do incr k done;
      add [ "bin/quint_audit_cli.ml"; "term-err"; String.sub main j (!k - j) ]
  | None -> ());
  (match sf_find_sub main "exit (contract_exit code)" with
  | Some _ -> add [ "bin/quint_audit_cli.ml"; "main-exit"; "contract_exit" ]
  | None -> ());
  let report = sf_path_lib "report.ml" in
  let make = sf_block_named report "make" in
  (match sf_find_sub make "exit_code =" with
  | Some i ->
      let line =
        List.find_opt
          (fun l -> has_substring l "exit_code =")
          (String.split_on_char '\n' (String.sub make i (String.length make - i)))
      in
      let body =
        match line with
        | Some l -> sf_squash l
        | None -> "<missing>"
      in
      add [ "lib/report.ml"; "make-exit-code"; body ]
  | None -> add [ "lib/report.ml"; "make-exit-code"; "<missing>" ]);
  let analysis = sf_path_lib "analysis.ml" in
  let ec = sf_block_named analysis "exit_code" in
  let body =
    match sf_find_sub ec "=" with
    | Some i -> sf_squash (String.sub ec (i + 1) (String.length ec - i - 1))
    | None -> "<missing>"
  in
  add [ "lib/analysis.ml"; "error-exit"; body ];
  let hl = sf_path_bin "horizon_lint.ml" in
  let hmain = sf_let_unit_block hl in
  (match sf_find_sub hmain "Cmd.eval' ~term_err:" with
  | Some i ->
      let j = i + String.length "Cmd.eval' ~term_err:" in
      let k = ref j in
      while !k < String.length hmain && hmain.[!k] >= '0' && hmain.[!k] <= '9' do incr k done;
      add [ "bin/horizon_lint.ml"; "term-err"; String.sub hmain j (!k - j) ]
  | None -> ());
  (match sf_find_sub hmain "match code with" with
  | Some i ->
      let line =
        List.find_opt
          (fun l -> has_substring l "match code with")
          (String.split_on_char '\n' (String.sub hmain i (String.length hmain - i)))
      in
      add
        [
          "bin/horizon_lint.ml";
          "main-exit";
          sf_squash (match line with Some l -> l | None -> "<missing>");
        ]
  | None -> ());
  let hlint = sf_block_named hl "lint" in
  let digits =
    String.split_on_char '\n' hlint
    |> List.filter_map (fun l ->
           let t = String.trim l in
           if String.length t = 1 && t.[0] >= '0' && t.[0] <= '9' then
             Some (String.make 1 t.[0])
           else
             match sf_find_sub t "else " with
             | Some i ->
                 let rest =
                   String.trim
                     (String.sub t (i + 5) (String.length t - i - 5))
                 in
                 let len = ref 0 in
                 while
                   !len < String.length rest
                   && rest.[!len] >= '0'
                   && rest.[!len] <= '9'
                 do
                   incr len
                 done;
                 if !len > 0 then Some (String.sub rest 0 !len) else None
             | None -> None)
  in
  add [ "bin/horizon_lint.ml"; "lint-exits"; String.concat "," digits ];
  List.rev !rows

let sf_drive_rows finding run_checks =
  let rows = ref [] in
  let add fields = rows := sf_join ("drive-layer" :: fields) :: !rows in
  let name_tbl = Hashtbl.create 16 and mode_tbl = Hashtbl.create 16 in
  List.iter
    (fun clause ->
      let lhs, rhs = sf_clause_parts clause in
      match sf_first_literal rhs with
      | None -> ()
      | Some lit ->
          List.iter (fun id -> Hashtbl.replace name_tbl id lit) (sf_check_ids lhs))
    (sf_clauses (sf_block_named finding "check_name"));
  let mode_ctor = Hashtbl.create 8 in
  List.iter
    (fun clause ->
      let lhs, rhs = sf_clause_parts clause in
      match sf_first_literal rhs with
      | None -> ()
      | Some lit ->
          let ctor = String.trim lhs in
          let ctor =
            if String.length ctor > 0 && ctor.[0] = '|' then
              String.trim (String.sub ctor 1 (String.length ctor - 1))
            else ctor
          in
          if ctor <> "" && ctor.[0] <> '_' then Hashtbl.replace mode_ctor ctor lit)
    (sf_clauses (sf_block_named finding "string_of_mode"));
  List.iter
    (fun clause ->
      let lhs, rhs = sf_clause_parts clause in
      let t = String.trim rhs in
      let len = ref 0 in
      while
        !len < String.length t
        &&
        let c = t.[!len] in
        (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
      do incr len done;
      let ctor = String.sub t 0 !len in
      let mode =
        Option.value ~default:"<missing>" (Hashtbl.find_opt mode_ctor ctor)
      in
      List.iter (fun id -> Hashtbl.replace mode_tbl id mode) (sf_check_ids lhs))
    (sf_clauses (sf_block_named finding "check_mode"));
  let layers = [ "QL004"; "QL007"; "QL010"; "QL011" ] in
  List.iter
    (fun id ->
      let name =
        Option.value ~default:"<missing>" (Hashtbl.find_opt name_tbl id)
      in
      let mode =
        Option.value ~default:"<missing>" (Hashtbl.find_opt mode_tbl id)
      in
      add [ "lib/finding.ml"; id; "name=" ^ sf_sanitize name; "mode=" ^ sf_sanitize mode ])
    layers;
  List.iter
    (fun (fn, block) ->
      if fn <> "" then
        List.iter
          (fun id ->
            if has_substring block ("Finding." ^ id) then
              add [ "lib/run_checks.ml"; id; "function=" ^ fn ])
          layers)
    (sf_top_level_blocks run_checks);
  List.rev !rows

let sf_resolution_rows run_checks =
  let rows = ref [] in
  let add fields =
    rows := sf_join ("resolution-shape" :: "lib/run_checks.ml" :: fields) :: !rows
  in
  let unq = sf_block_named run_checks "unqualified_import_name" in
  add
    [
      "unqualified_import_name";
      "import-wildcard";
      sf_line_with unq "def_name = Some \"*\"";
    ];
  add
    [
      "unqualified_import_name";
      "instance-wildcard";
      sf_line_with unq "qualified_name = None";
    ];
  let ret = sf_block_named run_checks "resolved_export_target" in
  add
    [
      "resolved_export_target";
      "alias-precedence";
      sf_line_with ret "aliased_module_name m target";
    ];
  add
    [
      "resolved_export_target";
      "module-fallback";
      sf_line_with ret "if declared target then Some target else None";
    ];
  let uc = sf_block_named run_checks "unit_closure" in
  add
    [
      "unit_closure";
      "unqualified-import";
      sf_line_with uc "unqualified_import_name d";
    ];
  add
    [
      "unit_closure";
      "reexport-target";
      sf_line_with uc "resolved_export_target ~declared m target";
    ];
  add
    [
      "unit_closure";
      "reexport-wildcard";
      sf_line_with uc "| Some \"*\" -> inner";
    ];
  add
    [
      "unit_closure";
      "reexport-named";
      sf_line_with uc "String.equal e.unit_declaration.Ir.name exported";
    ];
  let ns = sf_block_named run_checks "namespace_lookup" in
  add
    [
      "namespace_lookup";
      "wildcard-reexport";
      sf_line_with ns "| Some \"*\" -> true";
    ];
  add
    [
      "namespace_lookup";
      "named-reexport";
      sf_line_with ns "String.equal exported name";
    ];
  add
    [
      "namespace_lookup";
      "import-edge";
      sf_line_with ns "unqualified_import_name d";
    ];
  add
    [
      "namespace_lookup";
      "export-target";
      sf_line_with ns "resolved_export_target ~declared m target";
    ];
  List.iteri
    (fun i line ->
      add [ "namespace_lookup"; "walk-" ^ string_of_int (i + 1); sf_squash line ])
    (sf_all_lines_with ns "namespace_lookup ctx ~visited t name");
  let qt = sf_block_named run_checks "qualified_target" in
  add [ "qualified_target"; "split"; sf_line_with qt "split_qualified_name raw" ];
  add
    [
      "qualified_target";
      "alias-binding";
      sf_line_with qt "resolved_export_target ~declared m qualifier";
    ];
  add
    [
      "qualified_target";
      "member-provenance";
      sf_line_with qt "namespace_lookup ctx ~visited:[] t member";
    ];
  let cl = sf_block_named run_checks "closure_items" in
  let markers =
    [
      ("own-table", "Symbols.mem tbl.Symbols.by_name resolved");
      ("provenance", "namespace_lookup ctx ~visited:[] decl_module resolved");
      ("unit-scope", "Hashtbl.mem scope_tbl resolved");
    ]
  in
  let positioned =
    List.filter_map
      (fun (label, needle) ->
        match sf_find_sub cl needle with
        | Some i -> Some (i, label)
        | None -> None)
      markers
  in
  let ordered =
    List.sort (fun (a, _) (b, _) -> compare a b) positioned
    |> List.map snd
  in
  add
    [
      "closure_items";
      "resolution-order";
      String.concat ">" ordered;
    ];
  add
    [
      "closure_items";
      "qualified-branch";
      sf_line_with cl "qualified_target ctx decl_module name";
    ];
  add
    [
      "closure_items";
      "own-table";
      sf_line_with cl "Symbols.mem tbl.Symbols.by_name resolved";
    ];
  add
    [
      "closure_items";
      "provenance";
      sf_line_with cl "namespace_lookup ctx ~visited:[] decl_module resolved";
    ];
  add
    [
      "closure_items";
      "unit-scope";
      sf_line_with cl "Hashtbl.mem scope_tbl resolved";
    ];
  List.rev !rows

let sf_generated_rows () =
  let run_checks = sf_path_lib "run_checks.ml" in
  let checks = sf_path_lib "checks.ml" in
  let finding = sf_path_lib "finding.ml" in
  let report = sf_path_lib "report.ml" in
  let cli = sf_path_bin "quint_audit_cli.ml" in
  let rows =
    sf_receipt_rows run_checks
    @ sf_finding_site_rows "lib/run_checks.ml" run_checks
    @ sf_finding_site_rows "lib/checks.ml" checks
    @ sf_literal_rows "lib/run_checks.ml" run_checks
    @ sf_finding_map_rows finding
    @ sf_report_rows report
    @ sf_json_rows report
    @ sf_cli_rows cli
    @ sf_exit_rows ()
    @ sf_drive_rows finding run_checks
    @ sf_resolution_rows run_checks
  in
  List.sort_uniq String.compare rows

let sf_evidence_path =
  pick [ "evidence/generated-surface.txt"; "test/evidence/generated-surface.txt" ]

let sf_pin_rows () =
  if Sys.file_exists sf_evidence_path then
    String.split_on_char '\n' (read_file sf_evidence_path)
    |> List.filter (fun l -> String.length l > 0)
  else []

let sf_cell_name row =
  "surface site: "
  ^ String.map (fun c -> if c = '\t' || c = '\n' then ' ' else c) row

let sf_surface_suite () =
  let pin = sf_pin_rows () in
  let generated = sf_generated_rows () in
  let per_row =
    List.map
      (fun row ->
        Alcotest.test_case (sf_cell_name row) `Quick (fun () ->
            if not (List.mem row generated) then
              failf "surface row absent from the generated set: %s" row))
      pin
  in
  let coverage =
    Alcotest.test_case "surface table matches the generated set" `Quick (fun () ->
        let missing =
          List.filter (fun r -> not (List.mem r pin)) generated
        in
        let extra =
          List.filter (fun r -> not (List.mem r generated)) pin
        in
        if missing <> [] || extra <> [] then
          failf
            "surface pin drift: %d generated row(s) absent from the pin, %d pin row(s) absent from the generated set; first missing=%s; first extra=%s"
            (List.length missing) (List.length extra)
            (match missing with x :: _ -> x | [] -> "-")
            (match extra with x :: _ -> x | [] -> "-"))
  in
  per_row @ [ coverage ]

(* ---------- runner ---------- *)

let all_suites =
  [
      ("sha256", [ Alcotest.test_case "vectors" `Quick test_sha256 ]);
      ( "decode",
        [
          Alcotest.test_case "clean fixture decodes" `Quick test_decode_clean;
          Alcotest.test_case "unknown node preserved" `Quick test_decode_unknown_preserved;
          Alcotest.test_case "missing field names the path" `Quick test_decode_missing_field;
          Alcotest.test_case "wrong type names the path" `Quick test_decode_wrong_type;
          Alcotest.test_case "empty modules" `Quick test_decode_empty_modules;
          Alcotest.test_case "non-empty errors array" `Quick test_decode_errors_array;
          Alcotest.test_case "wrong stage" `Quick test_decode_stage;
          Alcotest.test_case "non-ASCII refused with offset" `Quick test_decode_non_ascii;
          Alcotest.test_case "missing map entry" `Quick test_decode_span_missing;
          Alcotest.test_case "invalid span" `Quick test_decode_span_invalid;
          Alcotest.test_case
            "irdecode i_module_end_is_own_closing_brace: module end is not a brace"
            `Quick test_decode_module_brace;
          Alcotest.test_case "sourceIndex mismatch" `Quick test_decode_source_index_mismatch;
          Alcotest.test_case "duplicate declaration name" `Quick test_decode_duplicate_name;
          Alcotest.test_case "table entry is not an object" `Quick test_decode_table_bad_entry;
          Alcotest.test_case "table entry has no name" `Quick test_decode_table_missing_name;
        ] );
      ( "irdecode",
        [
          Alcotest.test_case
            "irdecode i_imported_span_uses_own_source: imported span past main length EXPECTED-DECODE"
            `Quick test_decode_imported_span_past_main_length;
          Alcotest.test_case
            "irdecode i_no_silent_wrong_span: imported span past own source EXPECTED-REFUSE"
            `Quick test_decode_imported_span_past_own_source;
          Alcotest.test_case
            "irdecode i_span_decode_within_own_source: imported span inside both ranges EXPECTED-DECODE"
            `Quick test_decode_imported_span_in_both_ranges;
          Alcotest.test_case
            "irdecode i_imported_module_uses_own_source: imported module brace EXPECTED-DECODE"
            `Quick test_decode_module_imported_brace;
          Alcotest.test_case
            "irdecode i_no_wrong_source_brace: module end uses main brace EXPECTED-REFUSE"
            `Quick test_decode_module_wrong_source_brace;
          Alcotest.test_case
            "irdecode i_main_range_is_own_range: main span past own source EXPECTED-REFUSE"
            `Quick test_decode_main_span_past_own_source;
          Alcotest.test_case
            "irdecode i_nonsubject_not_in_census: const is a non-subject"
            `Quick test_declaration_const_is_nonsubject;
          Alcotest.test_case "declaration: var is a non-subject" `Quick
            test_declaration_var_is_nonsubject;
          Alcotest.test_case "declaration: typedef is a non-subject" `Quick
            test_declaration_typedef_is_nonsubject;
          Alcotest.test_case
            "irdecode i_census_is_subject: def is a reporting subject"
            `Quick test_declaration_def_is_subject;
          Alcotest.test_case
            "irdecode i_import_instance_evidence: import and instance decode as non-subjects EXPECTED-DECODE"
            `Quick test_decode_import_declaration;
          Alcotest.test_case "declaration: instance decodes as a non-subject EXPECTED-DECODE"
            `Quick test_decode_instance_declaration;
          Alcotest.test_case
            "irdecode i_assume_evidence: assume decodes as a non-subject EXPECTED-DECODE"
            `Quick test_decode_assume_declaration;
          Alcotest.test_case
            "irdecode i_unknown_kind_non_subject: unknown kind decodes as a non-subject EXPECTED-DECODE"
            `Quick test_decode_future_declaration;
          Alcotest.test_case
            "irdecode i_span_refusal_set: refusal is exactly the malformed set"
            `Quick test_decode_span_refusal_set;
          Alcotest.test_case
            "irdecode i_known_kind_decodes: every known kind decodes" `Quick
            test_decode_known_kind_decodes;
          Alcotest.test_case
            "irdecode i_source_map_contract: the eight source-map invariants"
            `Quick test_spec_i_source_map_contract;
          Alcotest.test_case
            "irdecode i_decl_kind_report_contract: the declaration and report-health invariants"
            `Quick test_spec_i_decl_kind_report_contract;
          Alcotest.test_case "irdecode i_contract: both composites" `Quick
            test_spec_i_contract;
        ] );
      ( "qcalc",
        [
          Alcotest.test_case "18-body pool" `Quick test_qcalc_pool;
          Alcotest.test_case "spine refusal" `Quick test_qcalc_spines;
          QCheck_alcotest.to_alcotest prop_exhaustive;
          QCheck_alcotest.to_alcotest prop_sound_true;
          QCheck_alcotest.to_alcotest prop_sound_false;
          QCheck_alcotest.to_alcotest prop_refuse;
          QCheck_alcotest.to_alcotest prop_eq_identity;
          QCheck_alcotest.to_alcotest prop_eq_distinct;
        ] );
      ( "rundisc",
        [
          Alcotest.test_case "rundisc i_total: 288-fact table (the full domain)" `Quick test_rundisc_table;
          QCheck_alcotest.to_alcotest prop_rundisc;
          Alcotest.test_case "init evidence cases" `Quick test_init_verdict_cases;
          QCheck_alcotest.to_alcotest prop_init_evidence;
          Alcotest.test_case
            "rundisc i_observation_rc_keyed / i_observation_verdict_rc_keyed / i_warning_no_violation_passes / i_autoinv_never_init_false: the 0.34 observation and auto-check shapes"
            `Quick test_observation_shapes;
        ] );
      ( "runner",
        [
          Alcotest.test_case "witness count parse" `Quick test_runner_witness_parse;
          Alcotest.test_case "observation count and outcome parse" `Quick
            test_runner_observation_parse;
          Alcotest.test_case "auto-check invariant names" `Quick
            test_runner_auto_invariant_names;
          Alcotest.test_case "QNT501 non-enumerable refusal" `Quick
            test_runner_non_enumerable_refusal;
          Alcotest.test_case "QNT501 refusal location" `Quick
            test_runner_refusal_location;
          Alcotest.test_case "state parse" `Quick test_runner_state_parse;
          Alcotest.test_case "Sys_error reason is path-independent" `Quick
            test_runner_sys_error_path_independent;
          Alcotest.test_case
            "rundisc i_drive_keyed_on_version: the at-least version keying" `Quick
            test_drive_keyed_on_version;
        ] );
      ( "checks",
        [
          Alcotest.test_case "QL001" `Quick test_ql001;
          Alcotest.test_case "QL002" `Quick test_ql002;
          Alcotest.test_case "QL002 field accessor" `Quick test_ql002_field;
          Alcotest.test_case "QL003" `Quick test_ql003;
          Alcotest.test_case "QL006" `Quick test_ql006;
          Alcotest.test_case "QL006 val chain" `Quick test_ql006_chain;
          Alcotest.test_case "QL006 opaque def" `Quick test_ql006_opaque_def;
          Alcotest.test_case "QL006 opaque def control" `Quick
            test_ql006_opaque_def_control;
          Alcotest.test_case "QL006 pure val chain" `Quick test_ql006_pure_chain;
          Alcotest.test_case "QL006 pure tautology" `Quick test_ql006_pure_tautology;
          Alcotest.test_case "QL006 subject constants" `Quick
            test_ql006_subject_constants;
          Alcotest.test_case "QL006 subject propositions" `Quick
            test_ql006_subject_propositions;
          Alcotest.test_case "QL006 corpus shapes" `Quick
            test_ql006_corpus_shapes;
          Alcotest.test_case "QL006 call refusal" `Quick
            test_ql006_call_refusal;
          Alcotest.test_case "QL006 param seed" `Quick test_ql006_param_seed;
          Alcotest.test_case "QP001 pure tautology" `Quick test_qp001_pure_tautology;
          Alcotest.test_case "QL006 parameterised subjects" `Quick
            test_ql006_parameterised_subjects;
          Alcotest.test_case "QP001 parameterised subjects" `Quick
            test_qp001_parameterised_subjects;
          Alcotest.test_case "QL006 pure parameter bound" `Quick
            test_ql006_pure_parameter_bound;
          Alcotest.test_case
            "QL006 fires on parameterised invariant/observation" `Quick
            test_ql006_parameterised_invariant_subjects;
          Alcotest.test_case "QP001 pure parameter bound" `Quick
            test_qp001_pure_parameter_bound;
          Alcotest.test_case "pure state-reading single report" `Quick
            test_pure_state_reading_single_report;
          Alcotest.test_case "pure state-reading bool control" `Quick
            test_pure_state_reading_bool_control;
          Alcotest.test_case "QL008" `Quick test_ql008;
          Alcotest.test_case "QL008 helper assigns all" `Quick
            test_ql008_helper_all;
          Alcotest.test_case "QL008 helper assigns some" `Quick
            test_ql008_helper_partial;
          Alcotest.test_case "QL008 helper chain" `Quick
            test_ql008_helper_chain;
          Alcotest.test_case "QL008 helper cycle" `Quick
            test_ql008_helper_cycle;
          Alcotest.test_case "QL008 genuine stutter" `Quick
            test_ql008_stutter;
          Alcotest.test_case "QL008 pure def control" `Quick
            test_ql008_pure_def;
          Alcotest.test_case "QL009" `Quick test_ql009;
          Alcotest.test_case "QL009 reachable through helper" `Quick
            test_ql009_reach_helper;
          Alcotest.test_case "QL009 genuine orphan" `Quick test_ql009_orphan;
          Alcotest.test_case "QL009 call cycle" `Quick test_ql009_cycle;
          Alcotest.test_case "QL009 let-wrapped step" `Quick
            test_ql009_let_step;
          Alcotest.test_case "QL009 unknown step body" `Quick
            test_ql009_unknown_step;
          Alcotest.test_case "QL001 unknown body" `Quick test_ql001_unknown_body;
          Alcotest.test_case "finding source attribution" `Quick
            test_report_source_imported;
          Alcotest.test_case "QL001 wrapper call" `Quick test_ql001_wrapper;
          Alcotest.test_case "QL001 genuinely thin action" `Quick
            test_ql001_thin_leaf;
          Alcotest.test_case "QL001 pure def control" `Quick
            test_ql001_pure_call;
          Alcotest.test_case "QP001" `Quick test_qp001;
          Alcotest.test_case "QP002" `Quick test_qp002;
          Alcotest.test_case "QP002 pure val" `Quick test_qp002_pureval;
          Alcotest.test_case "QP002 parameter shadow" `Quick
            test_qp002_param_shadow;
          Alcotest.test_case "QP002 renamed parameter" `Quick
            test_qp002_param_renamed;
          Alcotest.test_case "QP002 genuine state read" `Quick
            test_qp002_genuine_read;
            Alcotest.test_case "QP002 let binder shadow" `Quick
              test_qp002_let_shadow;
            Alcotest.test_case "clean fixture has no findings" `Quick test_clean_spec;
          ] );
        ( "coverage",
          [
            Alcotest.test_case
              "irdecode i_gated_parameterised_requires_coverage: the gated rows"
              `Quick test_coverage_rows_gated_parameterised;
            Alcotest.test_case
              "irdecode i_unowned_qualifier_requires_coverage: run, plain def, action"
              `Quick test_coverage_rows_unowned_qualifiers;
            Alcotest.test_case
              "irdecode i_property_qualifier_is_checked: the exemption is the admission"
              `Quick test_coverage_rows_exempt_subjects;
            Alcotest.test_case
              "qcalc i_new_kinds_are_subjects: nullary invariant and observation"
              `Quick test_qp001_new_kinds_are_subjects;
            Alcotest.test_case
              "irdecode i_census_is_subject / i_new_qualifiers_are_property_subjects / i_admission_requires_nullary / i_no_non_property_subject: the census"
              `Quick test_ql006_new_kinds_census;
            Alcotest.test_case
              "qcalc i_plain_val_forms_admitted / i_coverage_exemption_is_admission: the val forms at any arity"
              `Quick test_plain_val_forms_admitted;
            Alcotest.test_case
              "irdecode i_unchecked_qualifier_requires_coverage: an unknown qualifier is a row"
              `Quick test_coverage_rows_unknown_qualifier;
            Alcotest.test_case
              "irdecode i_every_uncheckable_decl_requires_coverage / i_coverage_only_for_unknown: the implemented rows and the owed set"
              `Quick test_coverage_rows_owed_set;
            Alcotest.test_case
              "qcalc i_void_is_a_fail: a constant body is a fail that exits 1"
              `Quick test_qp001_void_is_a_fail;
          ] );
        ( "horizons",
          [
            Alcotest.test_case "the live registry: the three debt rows" `Quick
              test_horizons_live_registry;
            Alcotest.test_case "a row removed while its class is unowned fails"
              `Quick test_horizons_missing_row_fails;
            Alcotest.test_case "the debt clock" `Quick
              test_horizons_debt_clock;
            Alcotest.test_case "a discharge claim without an owner" `Quick
              test_horizons_discharge_without_owner;
            Alcotest.test_case "two rows claiming one class" `Quick
              test_horizons_duplicate_class;
            Alcotest.test_case "an invented owner code" `Quick
              test_horizons_invented_owner;
            Alcotest.test_case
              "a real-but-wrong check does not own the class" `Quick
              test_horizons_wrong_owner;
            Alcotest.test_case "an evidence-free discharge" `Quick
              test_horizons_unevidenced_discharge;
            Alcotest.test_case "the evidenced retired row passes" `Quick
              test_horizons_evidenced_row_passes;
            Alcotest.test_case "the parser rejects trailing junk and two per line"
              `Quick test_horizons_parser_rejects;
            Alcotest.test_case "the discharger owns the class" `Quick
              test_horizons_wrong_discharger;
            Alcotest.test_case "the discharge date is a calendar date" `Quick
              test_horizons_calendar_date;
           Alcotest.test_case
              ":discharged is an exact token over unquoted text" `Quick
              test_horizons_discharged_field_is_a_token;
           Alcotest.test_case
              "the row grammar: fields are recognised at row-item positions" `Quick
              test_horizons_row_grammar;
           Alcotest.test_case
              "a field-shaped value is value text, exactly" `Quick
              test_horizons_field_shaped_value_is_text;
           QCheck_alcotest.to_alcotest prop_horizon_roundtrip;
           QCheck_alcotest.to_alcotest prop_horizon_corruption_rejected;
          ] );
      ( "report",
        [
          Alcotest.test_case "human table" `Quick test_report_human;
          Alcotest.test_case "json shape" `Quick test_report_json;
          Alcotest.test_case "exit codes and thresholds" `Quick test_exit_codes_and_thresholds;
          Alcotest.test_case "checks array order" `Quick test_report_check_order;
          Alcotest.test_case "dedup: same definition reported once" `Quick
            test_report_dedup_same_definition;
          Alcotest.test_case "QL009 scope row is skipped" `Quick
            test_report_ql009_scope_skipped;
          Alcotest.test_case "QL009 entry row keeps warn" `Quick
            test_report_ql009_entry_keeps_warn;
          Alcotest.test_case "findings always carry spans" `Quick
            test_report_findings_always_carry_spans;
          Alcotest.test_case "dedup seam pin" `Quick test_report_dedup_seam;
          Alcotest.test_case "QP003 absent" `Quick test_qp003_absent;
          Alcotest.test_case "mixed-severity row carries Info text" `Quick
            test_report_mixed_severity_info;
        ] );
      ( "pipeline",
        [
          Alcotest.test_case "clean exits 0" `Quick test_pipeline_clean;
          Alcotest.test_case "finding exits 1" `Quick test_pipeline_fail;
          Alcotest.test_case "two-level import attribution" `Quick
            test_pipeline_attribution_two_levels;
          Alcotest.test_case "imported finding reported once" `Quick
            test_pipeline_import_reported_once;
          Alcotest.test_case "QL009 classifies the entry module only" `Quick
            test_pipeline_ql009_entry_only;
          Alcotest.test_case "parse-once cache" `Quick test_pipeline_cache;
          Alcotest.test_case "analysis errors exit 2" `Quick test_pipeline_errors;
          Alcotest.test_case "non-ASCII classified without quint" `Quick
            test_pipeline_non_ascii_without_quint;
          Alcotest.test_case "two-run stability" `Quick test_report_two_run_stability;
          Alcotest.test_case "full clean exits 0" `Quick test_full_clean;
          Alcotest.test_case "observation unbounded quantifier skips"
            `Quick test_full_observation_unbounded_skip;
          Alcotest.test_case "supplied unbounded invariant skips" `Quick
            test_full_invariant_unbounded_skip;
          Alcotest.test_case "violated observation still fails with skip"
            `Quick test_full_observation_violated_skip;
          Alcotest.test_case "non-QNT501 observation error still fails"
            `Quick test_full_observation_error_not_skip;
          Alcotest.test_case "observation skip row is tied to the refusal" `Quick
            test_full_observation_skip_tied_to_declaration;
          Alcotest.test_case "declared observation init skip" `Quick
            test_full_declared_observation_init_skip;
          Alcotest.test_case "other init failures keep their teeth" `Quick
            test_full_init_failure_no_skip;
          Alcotest.test_case "a cross-file refusal emits no skip row" `Quick
            test_full_crossfile_no_skip_row;
          Alcotest.test_case
            "a cross-file supplied-invariant refusal emits no skip row" `Quick
            test_full_crossfile_invariant_no_skip_row;
          Alcotest.test_case
            "two unbounded observations each take their own skip row" `Quick
            test_full_two_unbounded_skip_rows;
          Alcotest.test_case
            "a helper-routed supplied invariant keeps its skip row" `Quick
            test_full_helper_routed_skip_row;
          Alcotest.test_case
            "a bounded observation sharing a source line takes no skip row"
            `Quick test_full_sameline_no_false_skip_row;
          Alcotest.test_case
            "the reversed same-line pair takes no bounded skip row" `Quick
            test_full_sameline_order_no_false_skip_row;
          Alcotest.test_case
            "the init auto-check tie takes no bounded skip row" `Quick
            test_full_sameline_init_no_false_skip_row;
          Alcotest.test_case "the span end-line boundary takes its skip row"
            `Quick test_full_span_edge_boundary_skip_row;
          Alcotest.test_case "the span start boundary takes its skip row"
            `Quick test_full_span_start_boundary_skip_row;
          Alcotest.test_case
            "a two-hop provenance walk keeps the supplied skip row" `Quick
            test_full_twohop_provenance_skip_rows;
          Alcotest.test_case
            "a three-hop provenance walk keeps the supplied skip row" `Quick
            test_full_threehop_provenance_skip_rows;
          Alcotest.test_case
            "a qualified reference keeps the supplied skip row" `Quick
            test_full_qualified_reference_skip_rows;
          Alcotest.test_case
            "the unit-scope fallback keeps the supplied skip row" `Quick
            test_full_unit_scope_fallback_skip_rows;
          Alcotest.test_case
            "a helper-of-helper provenance walk keeps the supplied skip row"
            `Quick test_full_helper_chain_provenance_skip_rows;
          Alcotest.test_case "the entry path spelling changes no skip row"
            `Quick test_full_path_spelling_no_false_row;
          Alcotest.test_case "mixed import layers keep their observation rows"
            `Quick test_full_mixed_import_layers;
          Alcotest.test_case
            "nested, multiline and page-spanning quantifiers keep their rows"
            `Quick test_full_quantifier_shape_skip_rows;
          Alcotest.test_case "full violation names the action" `Quick test_full_violation;
          Alcotest.test_case "full false init fails QL007" `Quick test_full_init_false;
          Alcotest.test_case "full witness/invariant roles" `Quick
            test_full_witness_invariant_roles;
          Alcotest.test_case
            "the 0.34 auto-check attribution is unconditional" `Quick
            test_full_auto_inv_no_witness;
          Alcotest.test_case "one declaration, one QL010 row" `Quick
            test_full_auto_inv_single_row;
          Alcotest.test_case
            "an imported invariant failure names its declaring module"
            `Quick test_full_auto_inv_imported_fail;
          Alcotest.test_case
            "an imported-only passing invariant is a named pass" `Quick
            test_full_auto_inv_imported_only_pass;
          Alcotest.test_case
            "the note survives a unit with no invariant at all" `Quick
            test_full_no_invariant_note;
          Alcotest.test_case
            "a supplied --invariant resolves over the audited unit"
            `Quick test_full_supplied_inv_imported;
          Alcotest.test_case
            "an unresolvable supplied name names the audited unit"
            `Quick test_full_supplied_inv_unresolved;
          Alcotest.test_case
            "a supplied name on an imported-only pass names what was \
             evaluated"
            `Quick test_full_supplied_inv_imported_pass;
          Alcotest.test_case
            "a supplied name is the only evaluator and is named"
            `Quick test_full_supplied_inv_val_pass;
          Alcotest.test_case
            "a qualified-import declaration is not of the audited unit"
            `Quick test_full_supplied_inv_qualified_refused;
          Alcotest.test_case
            "a library without init is skipped in supplied resolution"
            `Quick test_full_supplied_lib_without_init;
          Alcotest.test_case
            "a val library without init runs under both pins" `Quick
            test_full_supplied_lib_without_init_val;
          Alcotest.test_case
            "a drivable sibling lacking the name does not veto" `Quick
            test_full_supplied_drivable_sibling_lacks;
          Alcotest.test_case
            "two declaring units drive and report per-unit" `Quick
            test_full_supplied_two_declaring;
          Alcotest.test_case
            "two units sharing an imported failure both report it" `Quick
            test_full_shared_import_both_fail;
          Alcotest.test_case
            "the 0.34 auto-check reports both units' failure" `Quick
            test_full_shared_import_auto_both_fail;
          Alcotest.test_case
            "a single failing unit is not a duplicate" `Quick
            test_full_shared_import_one_fail;
          Alcotest.test_case
            "a val init does not make a library hostable" `Quick
            test_full_supplied_lib_val_init;
          Alcotest.test_case
            "a val init in the entry refuses the supplied name" `Quick
            test_full_supplied_entry_val_init;
          Alcotest.test_case
            "a unit-imported init hosts a supplied name" `Quick
            test_full_supplied_unit_imported_init;
          Alcotest.test_case
            "a two-hop init is not drivable (one-hop rule)" `Quick
            test_full_supplied_two_hop_init_not_hostable;
          Alcotest.test_case
            "a qualified-import init confers no hostability" `Quick
            test_full_supplied_qualified_init_not_hostable;
          Alcotest.test_case
            "a local init keeps the shadowed name local" `Quick
            test_full_supplied_shadow_local_init;
          Alcotest.test_case
            "a drivable sibling's same name never answers for the entry"
            `Quick test_full_supplied_shadow_hostability;
          Alcotest.test_case
            "a wildcard instance import joins the audited unit" `Quick
            test_full_instance_wild_supplied;
          Alcotest.test_case
            "an instance-imported init hosts a supplied name" `Quick
            test_full_instance_wild_init;
          Alcotest.test_case
            "the auto-check pass names the instance-imported module"
            `Quick test_full_instance_wild_auto_attribution;
          Alcotest.test_case
            "aliased imports stay outside the audited unit" `Quick
            test_full_import_alias_excluded;
          Alcotest.test_case
            "a re-export joins the audited unit" `Quick
            test_full_export_reexport_supplied;
          Alcotest.test_case
            "a re-exported init hosts a supplied name" `Quick
            test_full_export_reexport_init;
          Alcotest.test_case
            "the auto-check pass names the re-exported module" `Quick
            test_full_export_auto_attribution;
          Alcotest.test_case
            "a re-export chain reaches the leaf" `Quick
            test_full_export_chain_supplied;
          Alcotest.test_case
            "a re-export against an alias joins the unit" `Quick
            test_full_export_alias_supplied;
          Alcotest.test_case
            "the alias wins the collision quint resolves" `Quick
            test_full_export_alias_shadow_supplied;
          Alcotest.test_case
            "the collision without a re-export stays out of the unit"
            `Quick test_full_export_alias_shadow_nonexport;
          Alcotest.test_case
            "a named re-export admits only the names quint resolves"
            `Quick test_full_export_named_supplied;
          Alcotest.test_case "the named export of the only val joins"
            `Quick test_full_export_named_only;
          Alcotest.test_case "a wildcard hop keeps the chain's names"
            `Quick test_full_export_wild_indirect_supplied;
          Alcotest.test_case "an unre-exported sibling stays outside"
            `Quick test_full_export_named_sibling_outside;
          Alcotest.test_case
            "an unre-exported sibling stays outside a wildcard hop"
            `Quick test_full_export_wild_indirect_sibling;
          Alcotest.test_case
            "a val-only unit takes the census not-evaluated row"
            `Quick test_full_note_val_only_unit;
          Alcotest.test_case
            "a supplied val is the separate reading" `Quick
            test_full_val_only_unit_supplied;
          Alcotest.test_case
            "an out-of-unit parse-only declaration takes the run row"
            `Quick test_full_note_out_of_unit_parseonly;
          Alcotest.test_case
            "no init anywhere refuses the supplied name" `Quick
            test_full_supplied_no_init_anywhere;
          Alcotest.test_case
            "a qualified declaration stays non-eligible" `Quick
            test_full_supplied_qualified_not_rescued;
          Alcotest.test_case "the pass row names an imported module"
            `Quick test_full_shadow_attrib_pass;
          Alcotest.test_case "a local-only pass names nothing" `Quick
            test_full_local_only_pass_is_plain;
          Alcotest.test_case "a mixed pass names nothing" `Quick
            test_full_mixed_pass_is_plain;
          Alcotest.test_case
            "a qualified-import-only unit takes the not-evaluated note"
            `Quick test_full_qualified_import_note;
          Alcotest.test_case
            "QL010 wording names the drive the run took" `Quick
            test_ql010_wording_keyed_on_drive;
          Alcotest.test_case
            "an unresolved pass states the missing attribution"
            `Quick test_pass_wording_unresolved;
          Alcotest.test_case
            "rundisc i_ql004_red_is_a_finding: a zero witness count exits 1"
            `Quick test_full_witness_dead_red;
          Alcotest.test_case "full no init is a run error" `Quick
            test_full_no_init_init_error;
          Alcotest.test_case "full missing ITF evidence is exit 2" `Quick
            test_full_missing_itf_evidence;
          Alcotest.test_case "full corrupt ITF evidence is exit 2" `Quick
            test_full_corrupt_itf_evidence;
          Alcotest.test_case "full zero-state ITF evidence is exit 2" `Quick
            test_full_zero_state_itf_evidence;
          Alcotest.test_case
            "pipeline i_marker_is_not_a_binding: state shells are exit 2"
            `Quick test_full_shell_state_itf_evidence;
          Alcotest.test_case "full corrupt ITF diagnostic is byte-stable"
            `Quick test_full_corrupt_itf_diagnostic_stable;
          Alcotest.test_case "full unreadable ITF diagnostic is byte-stable"
            `Quick test_full_unreadable_itf_diagnostic_stable;
          Alcotest.test_case "full partial ITF evidence is disclosed" `Quick
            test_full_partial_itf_evidence;
          Alcotest.test_case "full partial ITF human report carries the count"
            `Quick test_full_partial_itf_human_count;
          Alcotest.test_case "full invariant name missing is exit 2" `Quick
            test_full_invariant_name_missing;
          Alcotest.test_case
            "a name no unit hosts is still the usage error" `Quick
            test_full_supplied_nowhere_still_usage_error;
          Alcotest.test_case "full invariant name action is exit 2" `Quick
            test_full_invariant_name_action;
          Alcotest.test_case "full invariant name pure def is exit 2" `Quick
            test_full_invariant_name_pure_def;
          Alcotest.test_case "full invariant name pure val is exit 2" `Quick
            test_full_invariant_name_pure_val;
          Alcotest.test_case "full non-boolean invariant is exit 2" `Quick
            test_full_invariant_nonboolean;
          Alcotest.test_case "full failure marker is structural" `Quick
            test_full_failure_marker_structural;
          Alcotest.test_case "full false-init detail is stable" `Quick
            test_full_false_init_detail;
          Alcotest.test_case "init skip fails closed on doctored error shapes"
            `Quick test_full_init_skip_format_drift_fail_closed;
          Alcotest.test_case "CLI did-not-run exits 2" `Quick
            test_cli_full_did_not_run_exit_2;
          Alcotest.test_case "CLI exit contract" `Quick test_cli_exit_contract;
          Alcotest.test_case
            "pipeline i_pass_requires_real_binding / i_no_pass_on_junk: junk-valued state is not an observation"
            `Quick test_full_junk_value_itf_evidence;
          Alcotest.test_case
            "pipeline i_refused_disclosed: refused state is disclosed"
            `Quick test_full_refused_state_disclosed;
          Alcotest.test_case
            "a shared interior line keeps the supplied skip row" `Quick
            test_full_interior_line_supplied_skip_rows;
          Alcotest.test_case
            "a coincident cross-file position does not double the tie" `Quick
            test_full_crossfile_position_no_double_match;
          Alcotest.test_case
            "a shadowed unit-scope name keeps the supplied skip row" `Quick
            test_full_shadow_own_decl_skip_rows;
          Alcotest.test_case
            "a shadowing sibling import keeps the supplied skip row" `Quick
            test_full_shadow_sibling_import_skip_rows;
          Alcotest.test_case
            "an Int unbounded observation takes its own skip row" `Quick
            test_full_int_second_unbounded_skip_rows;
          Alcotest.test_case
            "a multi-line observation takes its init skip row" `Quick
            test_full_init_multiline_observation_skip;
          Alcotest.test_case
            "a type-annotated observation takes its init skip row" `Quick
            test_full_init_annotated_observation_skip;
          Alcotest.test_case
            "a shared-line observation takes its init skip row" `Quick
            test_full_init_shared_line_observation_skip;
          Alcotest.test_case
            "an imported multi-line observation takes its init skip row"
            `Quick test_full_init_imported_multiline_skip;
          Alcotest.test_case
            "an alias-domain second observation takes its skip row" `Quick
            test_full_alias_domain_second_unbounded_skip_rows;
          Alcotest.test_case
            "a parameterised-domain second observation takes its skip row"
            `Quick test_full_param_domain_second_unbounded_skip_rows;
          Alcotest.test_case
            "the supplied row survives a prior val's leaked extent" `Quick
            test_full_overlap_supplied_row_survives_leak;
          Alcotest.test_case
            "the accounting row survives a prior val's leaked extent" `Quick
            test_full_overlap_accounting_row_survives_leak;
          Alcotest.test_case
            "a leaked witness extent takes no skip row" `Quick
            test_full_leak_extent_takes_no_skip_row;
          Alcotest.test_case
            "a witness val after the unbounded observation keeps the failure"
            `Quick test_full_val_after_veto_keeps_failure;
          Alcotest.test_case
            "a bounded observation neighbour's veto keeps the failure" `Quick
            test_full_bounded_obs_neighbour_veto;
          Alcotest.test_case
            "the tie resolves at one real span" `Quick
            test_full_tie_resolves_at_one_span;
          Alcotest.test_case
            "the maximal leak geometry awards on computed spans" `Quick
            test_full_overlap_max_awards_on_computed_spans;
          Alcotest.test_case
            "the env-bound scan chain terminates on a shadowed parameter"
            `Quick test_full_env_cycle_scan_terminates;
          Alcotest.test_case
            "a swapped-parameter chain keeps its accounting row"
            `Quick test_full_swapped_param_accounting_row;
          Alcotest.test_case
            "the no-swap control keeps its accounting row"
            `Quick test_full_noswap_accounting_control;
          Alcotest.test_case
            "a true parameter cycle terminates and drops the row"
            `Quick test_full_true_cycle_drops_accounting_row;
        ] );
      ( "sync",
        [
          Alcotest.test_case "spec invariant to cell map" `Quick
            test_spec_cell_map_mirror;
          Alcotest.test_case "README catalogue, exits and options" `Quick
            test_readme_sync;
        ] );
    ]

let () =
  match Sys.getenv_opt "QUINT_AUDIT_EMIT_SURFACE" with
  | Some "1" ->
      List.iter print_endline (sf_generated_rows ());
      exit 0
  | _ ->
      let surface_suite = sf_surface_suite () in
      let suites =
        match Sys.getenv_opt "QUINT_AUDIT_SURFACE_ONLY" with
        | Some "1" -> [ ("surface", surface_suite) ]
        | _ -> all_suites @ [ ("surface", surface_suite) ]
      in
      Alcotest.run "quint-audit" suites
