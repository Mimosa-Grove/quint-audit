(** The run-driving checks: the QL004 RUN half, both QL007 halves, QL010 and
    QL011.

    Every invocation is pinned: an explicit
    backend, verbosity, sample count and step bound. The classification is the
    three-state discipline in [Run_disc]: a run that did not execute is an
    analysis error (exit 2), never a pass and never a lint finding. A run's
    invariant and action names are carried from the invocation, never read
    from default-verbosity output. See README.md (Usage).
    Licence: AGPLv3 - see LICENSE. *)

type options = { quint : string; pins : Runner.pins; invariants : string list }

let ( let* ) result f =
  match result with Ok value -> f value | Error _ as error -> error

let spec_path ctx = ctx.Checks.program.Ir.source_path
let module_name ctx = ctx.Checks.module_.Ir.module_name

(* The observed quint version, parsed as a (major, minor) pair - the only
   comparison the tool makes (spec/README.md, the 0.34 support window). An
   absent or unparseable string is never at least anything: it takes the
   0.33 witness drive and by itself never sends the audit to exit 2. *)
let parse_version_pair text =
  match String.split_on_char '.' text with
  | major :: minor :: _ -> (
      match (int_of_string_opt major, int_of_string_opt minor) with
      | Some major, Some minor -> Some (major, minor)
      | _ -> None)
  | _ -> None

let version_at_least ~major ~minor text =
  match parse_version_pair text with
  | Some (found_major, found_minor) ->
      found_major > major
      || (found_major = major && found_minor >= minor)
  | None -> false

(* The QL004 drive is keyed on the observed version under the at-least
   reading: 0.34.0 and every later release take the observation drive, judged
   on the parsed (major, minor) pair; 0.33.1 and an unparseable string take
   the 0.33 witness drive. The result carries the drive's own label (the
   observed major.minor pair), so a message about a driven run names the
   release that drove it rather than a hardcoded one. *)
let version_label text =
  match parse_version_pair text with
  | Some (major, minor) -> Printf.sprintf "%d.%d" major minor
  | None -> "the observed release"

let observed_drive ~quint ~pins =
  match Quint_parse.version ~quint ~timeout_s:pins.Runner.timeout_s with
  | Some version when version_at_least ~major:0 ~minor:34 version ->
      Some (version_label version)
  | _ -> None

let decl_of ctx name =
  List.find_opt
    (fun (d : Ir.declaration) -> d.Ir.name = name)
    ctx.Checks.module_.Ir.declarations

let witness_candidates ctx =
  Checks.vals ctx
  (* QL004's census is state-reading plain vals; pure declarations are
     reporting subjects for QL006/QP001 but not witnesses. Under 0.34 a
     nullary `observation` carries the same witness role (the disposition
     map's observation row). A witness is a nullary value quint can evaluate
     by name, so a parameterised val is not a candidate. *)
  |> List.filter (fun (d : Ir.declaration) ->
     d.Ir.qualifier = Some Ir.Val || d.Ir.qualifier = Some Ir.Observation)
  |> List.filter (fun (d : Ir.declaration) -> d.Ir.params = [])
  |> List.filter (fun (d : Ir.declaration) ->
      match d.Ir.body with
      | None -> false
      | Some body ->
          let refs = Symbols.referenced_names ctx.Checks.symbols body in
          let reads_var =
            List.exists
              (fun (name, _) ->
                Symbols.mem ctx.Checks.symbols.Symbols.vars name)
              refs.Symbols.refs
          in
          reads_var
          &&
          match Qcalc.classify body with Qcalc.Refused _ -> false | _ -> true)

(* The audited unit's name scope: the names a quint drive for the entry module
   resolves without a prefix, each with the declaration that provides it and
   the module that declares it. The scope is the unit, and it is name-granular:
   a name joins the unit only when quint resolves that name at the entry.
   Two routes reach a name unqualified: an unqualified import of the entry
   (`import M.*`, and `import M(args).*`, whose instance record has no
   qualifiedName), and a re-export (`export M.*` or `export M.name`) declared
   by a module whose namespace the drive can reach. A re-export is a
   name-provider for the importing module: `export M.*` provides every name
   quint resolves in M's namespace, and `export M.name` provides that one name
   and nothing else. A module is never admitted whole for a named export, so an
   evaluable sibling the export does not name stays outside the unit, and a
   supplied name over it is the usage error rather than a drive quint refuses.
   quint resolves re-export chains, measured to three export hops, so the walk
   follows every re-export it can reach. A plain or instance import of a
   NON-entry module is not followed, because quint does not re-export it (the
   one-hop rule). A qualified import (`import M`) and an aliased instance
   (`import M(args) as N`) reach their declarations only through the `M::` or
   `N::` prefix, so those declarations stay outside the unit; when a later
   `export` re-exports them, the declaration is reachable unqualified, and an
   export may name the alias (`export N.*`), which quint resolves to the
   aliased module, so the alias is mapped through the same module's import
   record. Where an export's name is both a module-local alias and a top-level
   module, quint resolves the alias, so the audit follows the alias and never
   re-decides the collision; a name that resolves to neither is refused, never
   dropped. The auto census, the supplied-name resolution, the hostability
   rule and the drive all read this one scope (README, the `--invariant`
   bullets). *)

let unqualified_import_name (d : Ir.declaration) =
  match d.Ir.kind with
  | Ir.NonSubject (Ir.Import { proto_name; def_name = Some "*"; _ }) ->
      proto_name
  | Ir.NonSubject (Ir.Instance { proto_name; qualified_name = None }) ->
      proto_name
  | _ -> None

(* A declaration the audited unit's name scope provides, with the module that
   declares it. *)
type unit_decl = {
  unit_module : Ir.module_;
  unit_declaration : Ir.declaration;
}

(* A re-export written against an alias (`export N.*`, where the same module
   declared `import M(...) as N`) names the alias; quint resolves it to the
   imported module, so the alias is mapped through that import record. *)
let aliased_module_name (m : Ir.module_) name =
  List.find_map
    (fun (d : Ir.declaration) ->
      match d.Ir.kind with
      | Ir.NonSubject (Ir.Import { proto_name; qualified_name = Some alias; _ })
      | Ir.NonSubject (Ir.Instance { proto_name; qualified_name = Some alias })
        ->
          if String.equal alias name then proto_name else None
      | _ -> None)
    m.Ir.declarations

(* The export target as quint resolves it: a module-local import binding of
   that name takes precedence over a program-level module of the same name.
   That precedence is quint's own resolution, not an audit choice - measured on
   both pins, quint evaluates the aliased module's declaration and never a
   same-named top-level module - so the audit uses it and never picks between
   the two bindings. A target that names neither is unresolvable. *)
let resolved_export_target ~declared (m : Ir.module_) target =
  match aliased_module_name m target with
  | Some name -> Some name
  | None -> if declared target then Some target else None

let module_named ctx name =
  List.find_opt
    (fun (m : Ir.module_) -> String.equal m.Ir.module_name name)
    ctx.Checks.program.Ir.modules

(* The scope, plus the first export edge that names no module the audit can
   resolve. The caller refuses on that edge: dropping it loses every name the
   export reaches, and a supplied name then looks as if nothing was supplied. *)
let unit_closure ctx =
  let unresolved = ref None in
  let declared name = Option.is_some (module_named ctx name) in
  let target_module (m : Ir.module_) target =
    match resolved_export_target ~declared m target with
    | None ->
        if Option.is_none !unresolved then
          unresolved := Some (m.Ir.module_name, target);
        None
    | Some name -> module_named ctx name
  in
  (* The module's own declarations, in declaration order. A nameless
     declaration (an import, an export) provides no name. *)
  let own_decls (m : Ir.module_) =
    List.filter_map
      (fun (d : Ir.declaration) ->
        if String.equal d.Ir.name "" then None
        else Some { unit_module = m; unit_declaration = d })
      m.Ir.declarations
  in
  (* The names a module's namespace provides: its own declarations, then what
     its re-exports contribute, in declaration order. A module is walked at
     most once per chain, so a cyclic re-export chain terminates. *)
  let rec reexports ~visited (m : Ir.module_) =
    List.concat_map
      (fun (d : Ir.declaration) ->
        match d.Ir.kind with
        | Ir.NonSubject (Ir.Export { proto_name; def_name }) -> (
            match proto_name with
            | None -> []
            | Some target -> (
                match target_module m target with
                | None -> []
                | Some target_module ->
                    let name = target_module.Ir.module_name in
                    if List.mem name visited then []
                    else
                      let inner =
                        namespace_of ~visited:(name :: visited) target_module
                      in
                      match def_name with
                      | Some "*" -> inner
                      | Some exported ->
                          List.filter
                            (fun (e : unit_decl) ->
                              String.equal e.unit_declaration.Ir.name exported)
                            inner
                      | None -> []))
        | _ -> [])
      m.Ir.declarations
  and namespace_of ~visited (m : Ir.module_) =
    own_decls m @ reexports ~visited m
  in
  let entry = ctx.Checks.module_ in
  let imported =
    List.concat_map
      (fun (d : Ir.declaration) ->
        match unqualified_import_name d with
        | None -> []
        | Some name -> (
            match module_named ctx name with
            | Some m when not (String.equal name entry.Ir.module_name) ->
                namespace_of ~visited:[ entry.Ir.module_name; name ] m
            | _ -> []))
      entry.Ir.declarations
  in
  let scope =
    own_decls entry @ imported
    @ reexports ~visited:[ entry.Ir.module_name ] entry
  in
  let seen = Hashtbl.create 16 in
  let deduped =
    List.filter
      (fun (e : unit_decl) ->
        let name = e.unit_declaration.Ir.name in
        if Hashtbl.mem seen name then false
        else begin
          Hashtbl.add seen name ();
          true
        end)
      scope
  in
  (deduped, !unresolved)

let unit_scope ctx = fst (unit_closure ctx)

(* A module can host a supplied --invariant name only when its audited unit can
   drive an init run: an `init` ACTION - the module's own, or one an
   unqualified import or re-export provides. Hostability is the unit's
   property, because the drive executes whichever file declares the init; a
   plain import two hops away is not re-exported, so the search never follows
   it - the same scope the drive, the census and name resolution read.
   Without an init action in that scope no invariant run for the module can
   start, so supplied-name resolution skips the module rather than failing
   the whole audit (README, the `--invariant` bullets). A declaration named
   `init` that is not an action - a nullary `val init`, say - does not make
   the module hostable: quint refuses to drive the name (QNT501), so no run
   could start. *)
let is_init_action (d : Ir.declaration) =
  String.equal d.Ir.name "init"
  && d.Ir.kind = Ir.Def
  && d.Ir.qualifier = Some Ir.Action

let module_can_drive ctx =
  List.exists
    (fun (e : unit_decl) -> is_init_action e.unit_declaration)
    (unit_scope ctx)

(* Whether any module of the file has an `init` action to drive. No such
   module means no supplied name can be evaluated at all, which is the
   contracted usage error rather than a silent skip. *)
let program_can_drive ctx =
  List.exists
    (fun (m : Ir.module_) -> List.exists is_init_action m.Ir.declarations)
    ctx.Checks.program.Ir.modules

(* The declaration shape, for a usage diagnostic. *)
let declaration_shape (d : Ir.declaration) =
  let shape =
    match (d.Ir.kind, d.Ir.qualifier) with
    | Ir.NonSubject (Ir.Import _), _ -> "import"
    | Ir.NonSubject (Ir.Instance _), _ -> "instance"
    | Ir.NonSubject (Ir.Export _), _ -> "export"
    | Ir.NonSubject (Ir.Assume _), _ -> "assume"
    | Ir.NonSubject (Ir.Unmodelled { kind }), _ -> kind
    | Ir.Const, _ -> "const"
    | Ir.Var, _ -> "var"
    | Ir.TypeDef, _ -> "type"
    | Ir.Def, Some Ir.Val -> "val"
    | Ir.Def, Some Ir.PureVal -> "pure val"
    | Ir.Def, Some Ir.PureDef -> "pure def"
    | Ir.Def, Some Ir.Action -> "action"
    | Ir.Def, Some Ir.Temporal -> "temporal"
    | Ir.Def, Some Ir.Run -> "run"
    | Ir.Def, Some Ir.PlainDef -> "def"
    | Ir.Def, Some Ir.Invariant -> "invariant"
    | Ir.Def, Some Ir.Observation -> "observation"
    | Ir.Def, Some (Ir.OtherQualifier other) -> other
    | Ir.Def, None -> "declaration"
  in
  if d.Ir.params <> [] then shape ^ " with parameters" else shape

(* The QL010/QL011 object: the vals the caller declared with
   --invariant, and under 0.34 the nullary `invariant` declarations the
   census admits (spec/irdecode.qnt `censusCandidate`: kind Def, a `val`
   or `invariant` qualifier, nullary, with a body). Witness candidates are a
   different role and never feed these checks.

   A supplied name resolves over the audited unit's name scope - the entry
   module's own names plus the names its unqualified imports and their
   re-exports provide - the same scope the 0.34 auto-check census and the drive
   read: the entry module's own declarations resolve first, then the imported
   names. A declaration reached only through a qualified import, or one the
   unit's re-exports do not name, is outside that scope, because the drive for
   the entry module cannot execute it; a name that resolves to no declaration
   of the scope, or to a declaration whose shape is not evaluable as an
   invariant, is a usage error naming what was searched. The audit drives
   the modules whose unit provides the supplied
   name - per-unit drive, per-unit report. A module whose unit does not host
   the name, drivable or not, skips the name instead of vetoing the run
   whenever a drivable unit of the file hosts it; when no drivable unit of
   the file hosts it, nothing can evaluate the name and it is the contracted
   usage error, and when no module in the file has an `init` action, the
   usage error names the module that cannot host the run rather than a
   silent skip. *)
let invariant_decl ctx name =
  let qualifies (d : Ir.declaration) =
    d.Ir.kind = Ir.Def
    && (d.Ir.qualifier = Some Ir.Val || d.Ir.qualifier = Some Ir.Invariant)
    && d.Ir.params = [] && Option.is_some d.Ir.body
  in
  let rec unit_search = function
    | [] -> None
    | (e : unit_decl) :: rest -> (
        if qualifies e.unit_declaration
           && String.equal e.unit_declaration.Ir.name name
        then Some (e.unit_module, e.unit_declaration)
        else unit_search rest)
  in
  match decl_of ctx name with
  | Some d when qualifies d -> Ok (module_name ctx, d)
  | Some d ->
      Error
        (Printf.sprintf
             "`--invariant=%s` names declaration `%s` (%s); only a nullary `val` or `invariant` with a body can be evaluated as an invariant"
             name d.Ir.name (declaration_shape d))
  | None -> (
      match unit_search (unit_scope ctx) with
      | Some (m, d) -> Ok (m.Ir.module_name, d)
      | None ->
          Error
            (Printf.sprintf
               "`--invariant=%s` names no invariant of the audited unit" name))

let invariant_decls ctx names =
  let rec go acc = function
    | [] -> Ok (List.rev acc)
    | name :: rest -> (
        match invariant_decl ctx name with
        | Ok (declaring, d) -> go ((declaring, d) :: acc) rest
        | Error reason ->
            Error
              (Analysis.Run_failed { stage = "invariant declaration"; reason }))
  in
  go [] names

let run_failed stage reason = Error (Analysis.Run_failed { stage; reason })

(* The explicit skip row for a declaration quint cannot observe because its
   quantifier ranges over an unbounded domain (QNT501 non-enumerable). It is
   an Info coverage note: visible in the report and counted in the summary,
   never a pass claim and never a failure. *)
let observation_skip_message name =
  Printf.sprintf "observation skipped: unbounded quantifier, QNT501, %s" name

(* The init-layer skip row: the declared-observation auto-check at init is
   refused with QNT501 because a quantifier ranges over an unbounded domain.
   The receipt names the observation; the row is an Info coverage note,
   counted in the summary, never a silent pass. *)
let init_observation_skip_message name =
  Printf.sprintf
    "init observation auto-check skipped: unbounded quantifier, QNT501, %s"
    name

let action_coverage_skip_message name =
  Printf.sprintf "action coverage skipped: unbounded quantifier, QNT501, %s"
    name

(* A source location compared as (line, column), both 0-based, matching
   the positions quint's source map emits. The refusal location is 1-based
   in quint's output, so the conversion subtracts one first. *)
let position_le (a : Ir.position) (b : Ir.position) =
  a.Ir.line < b.Ir.line
  || (a.Ir.line = b.Ir.line && a.Ir.column <= b.Ir.column)

(* The 0-based line and column of a byte index in [text]. quint's map ends
   a multi-line node's span at the start line plus the byte count, which
   overshoots the closing brace's column by every earlier line's length, so
   the tie recomputes both positions from the source indices against the
   file's own bytes (the computed-span basis, README step 5). *)
let real_position ~text index =
  let limit = String.length text in
  let index = if index > limit then limit else if index < 0 then 0 else index in
  let rec go i line line_start =
    if i >= index then { Ir.line = line; column = index - line_start; index }
    else if String.unsafe_get text i = '\n' then go (i + 1) (line + 1) (i + 1)
    else go (i + 1) line line_start
  in
  go 0 0 0

(* The file a span names: the entry's text travels in the program, an
   imported file is read fresh, and an unreadable file certifies nothing. *)
let source_text_of ctx file =
  if String.equal file (spec_path ctx) then
    Some ctx.Checks.program.Ir.source_text
  else try Some (Quint_parse.read_file file) with Sys_error _ -> None

let location_in_span ~get_text ~path ~line ~column (span : Ir.span)
    (file : string) =
  String.equal file path
  &&
  match get_text file with
  | None -> false
  | Some text ->
      let pos = { Ir.line = line - 1; column = column - 1; index = 0 } in
      let start = real_position ~text span.Ir.start_pos.Ir.index in
      let end_pos = real_position ~text span.Ir.end_pos.Ir.index in
      position_le start pos && position_le pos end_pos

(* The full extent of a declaration: from its name token to the end of its
   body span. The refusal location falls inside this span when the
   declaration carries the quantifier the refusal cites. *)
let declaration_extent ctx (d : Ir.declaration) =
  match d.Ir.body with
  | None -> None
  | Some body ->
      let node = Ir.expr_id body in
      (match Checks.span_of ctx node with
      | None -> None
      | Some body_span ->
          Some
            ( {
                Ir.start_pos = d.Ir.decl_span.Ir.start_pos;
                end_pos = body_span.Ir.end_pos;
              },
              Checks.source_of ctx node ))

(* The unit observation declarations whose own extent contains the refusal
   location. More than one means two candidate spans overlap and the tie is
   ambiguous: fail closed. *)
let unit_observation_span_matches ctx ~path ~line ~column =
  let get_text = source_text_of ctx in
  List.filter_map
    (fun (e : unit_decl) ->
      let d = e.unit_declaration in
      if d.Ir.qualifier <> Some Ir.Observation then None
      else
        match declaration_extent ctx d with
        | Some (span, file)
          when location_in_span ~get_text ~path ~line ~column span file ->
            Some d
        | _ -> None)
    (unit_scope ctx)

(* The declared observation an init QNT501 refusal names: the one unit
   observation whose own extent contains the refusal's location, in the
   refusal's own file. The tie is shape-independent: the excerpt line is
   never read, so a multi-line body, a type annotation or a shared source
   line ties the same way. Zero or two containing spans fail closed: no
   skip row and the init failure reports as before. *)
let init_observation_skip ctx text =
  match Runner.refusal_location text with
  | Some (path, line_no, col_no) -> (
      match (int_of_string_opt line_no, int_of_string_opt col_no) with
      | Some line, Some column -> (
          match unit_observation_span_matches ctx ~path ~line ~column with
          | [ d ] -> Some d
          | _ -> None)
      | _ -> None)
  | None -> None

(* A qualified reference splits into its qualifier and member name. *)
let split_qualified_name name =
  let n = String.length name in
  let rec find i last =
    if i + 1 >= n then last
    else if name.[i] = ':' && name.[i + 1] = ':' then find (i + 2) (Some i)
    else find (i + 1) last
  in
  match find 0 None with
  | None -> None
  | Some i ->
      Some (String.sub name 0 i, String.sub name (i + 2) (n - i - 2))

(* The names a module's namespace provides for provenance: its own
   declarations, then what its unqualified imports provide, then what its
   re-exports provide. The walk follows imports and re-exports through any
   number of hops, with a visited guard for cycles. *)
let rec namespace_lookup ctx ~visited (m : Ir.module_) name =
  if List.mem m.Ir.module_id visited then None
  else
    let visited = m.Ir.module_id :: visited in
    let own =
      List.find_opt
        (fun (d : Ir.declaration) ->
          String.equal d.Ir.name name
          && match d.Ir.kind with Ir.NonSubject _ -> false | _ -> true)
        m.Ir.declarations
    in
    match own with
    | Some d -> Some (m, d)
    | None -> (
        let from_import =
          List.find_map
            (fun (d : Ir.declaration) ->
              match unqualified_import_name d with
              | None -> None
              | Some target -> (
                  match module_named ctx target with
                  | None -> None
                  | Some t -> namespace_lookup ctx ~visited t name))
            m.Ir.declarations
        in
        match from_import with
        | Some _ as found -> found
        | None ->
            let declared target = Option.is_some (module_named ctx target) in
            List.find_map
              (fun (d : Ir.declaration) ->
                match d.Ir.kind with
                | Ir.NonSubject
                    (Ir.Export { proto_name = Some target; def_name }) -> (
                    let exports_name =
                      match def_name with
                      | Some "*" -> true
                      | Some exported -> String.equal exported name
                      | None -> false
                    in
                    if not exports_name then None
                    else
                      match resolved_export_target ~declared m target with
                      | None -> None
                      | Some target_name -> (
                          match module_named ctx target_name with
                          | None -> None
                          | Some t -> namespace_lookup ctx ~visited t name))
                | _ -> None)
              m.Ir.declarations)

(* The declaration a qualified reference names: the qualifier resolves
   through the declaring module's import bindings (a module name or an
   import alias), then the member resolves in that module's namespace. *)
let qualified_target ctx (m : Ir.module_) raw =
  match split_qualified_name raw with
  | None -> None
  | Some (qualifier, member) ->
      let declared target = Option.is_some (module_named ctx target) in
      (match resolved_export_target ~declared m qualifier with
      | None -> None
      | Some target_name -> (
          match module_named ctx target_name with
          | None -> None
          | Some t -> namespace_lookup ctx ~visited:[] t member))

(* The unit declarations a drive's candidate transitively references, each
   with its body span, the file the span sits in and the body itself. A
   refusal site inside one of their body spans, in the same file, is the
   candidate's own unbounded quantifier (a conjunct law the supplied name
   composes, for example). The unit's auto-checked observations stay outside
   the closure unless referenced, so a sibling's refusal keeps the run's
   teeth.

   A reference resolves in the declaring module's own symbol table first.
   A declaration outside the audited module then resolves through the
   declaring module's provenance walk through its imports and re-exports,
   with the audited unit's name scope as fallback, so a shadowing name of
   the audited unit never erases the declaring module's own law. A
   declaration of the audited module resolves in its own symbol table and
   then the audited unit's name scope. A qualified reference resolves
   through the declaring module's import binding. The walk follows any
   number of hops. *)
type closure_item = {
  cspan : Ir.span;
  cfile : string;
  cbody : Ir.expr option;
  cmodule : Ir.module_;
}

let closure_items ctx (d : Ir.declaration) : closure_item list =
  let seen = Hashtbl.create 8 in
  let items = ref [] in
  let scope_tbl = Hashtbl.create 16 in
  List.iter
    (fun (e : unit_decl) ->
      Hashtbl.replace scope_tbl e.unit_declaration.Ir.name
        e.unit_declaration)
    (unit_scope ctx);
  let decl_modules = Hashtbl.create 32 in
  List.iter
    (fun (m : Ir.module_) ->
      List.iter
        (fun (x : Ir.declaration) ->
          Hashtbl.replace decl_modules x.Ir.decl_id m)
        m.Ir.declarations)
    ctx.Checks.program.Ir.modules;
  let tables = Hashtbl.create 8 in
  let own_table (m : Ir.module_) =
    match Hashtbl.find_opt tables m.Ir.module_id with
    | Some t -> t
    | None ->
        let t =
          Symbols.build
            ~resolution:ctx.Checks.program.Ir.resolution m
        in
        Hashtbl.replace tables m.Ir.module_id t;
        t
  in
  let rec visit (decl : Ir.declaration) =
    if Hashtbl.mem seen decl.Ir.decl_id then ()
    else begin
      Hashtbl.replace seen decl.Ir.decl_id ();
      match decl.Ir.body with
      | None -> ()
      | Some body ->
          let node = Ir.expr_id body in
          let decl_module =
            match Hashtbl.find_opt decl_modules decl.Ir.decl_id with
            | Some m -> m
            | None -> ctx.Checks.module_
          in
          (match Checks.span_of ctx node with
          | Some span ->
              items :=
                {
                  cspan = span;
                  cfile = Checks.source_of ctx node;
                  cbody = Some body;
                  cmodule = decl_module;
                }
                :: !items
          | None -> ());
          let tbl = own_table decl_module in
          let refs = Symbols.referenced body in
          List.iter
            (fun (name, id) ->
              let resolved =
                match
                  Ir.IntMap.find_opt id ctx.Checks.program.Ir.resolution
                with
                | Some n -> n
                | None -> name
              in
              let target =
                match split_qualified_name name with
                | Some _ ->
                    Option.map snd (qualified_target ctx decl_module name)
                | None ->
                    if Symbols.mem tbl.Symbols.by_name resolved then
                      match Symbols.find_opt tbl.Symbols.by_name resolved with
                      | Some sym -> Some sym.Symbols.sym_decl
                      | None -> None
                    else if
                      decl_module.Ir.module_id
                      <> ctx.Checks.module_.Ir.module_id
                    then (
                      match
                        Option.map snd
                          (namespace_lookup ctx ~visited:[] decl_module resolved)
                      with
                      | Some _ as found -> found
                      | None -> Hashtbl.find_opt scope_tbl resolved)
                    else if Hashtbl.mem scope_tbl resolved then
                      Hashtbl.find_opt scope_tbl resolved
                    else None
              in
              match target with Some target_decl -> visit target_decl | None -> ())
            refs.Symbols.refs
    end
  in
  visit d;
  !items

(* The closure spans that contain the refusal location, in the refusal's
   own file. [None] when the refusal carries no parsable location. *)
let closure_refusal_matches ctx d text =
  match Runner.refusal_location text with
  | None -> None
  | Some (path, line_no, col_no) -> (
      match (int_of_string_opt line_no, int_of_string_opt col_no) with
      | Some line, Some column ->
          let get_text = source_text_of ctx in
          Some
            (List.filter
               (fun (item : closure_item) ->
                 location_in_span ~get_text ~path ~line ~column item.cspan
                   item.cfile)
               (closure_items ctx d))
      | _ -> None)

(* The skip row a drive earns: the QNT501 refusal points inside exactly one
   of the drive's own declaration's transitive body spans, in the same file.
   Quint's refusal cites the quantifier's `at <path>:<line>:<col>` location;
   the location binds only within that file and that declaration's span
   interior, so the tie reads both line and column. A location inside two
   candidate spans is ambiguous and fails closed; a refusal outside every
   span - another file, an unbounded sibling's auto-check refusing every run
   in the unit - is every other observation failure: it keeps the run's
   teeth. *)
let drive_skip_refusal ctx d text =
  match closure_refusal_matches ctx d text with
  | None -> false
  | Some matches -> List.length matches = 1

(* A refusal location inside two candidate closure spans is ambiguous: the
   tie fails closed and awards no skip row. *)
let ambiguous_drive_refusal ctx d text =
  match closure_refusal_matches ctx d text with
  | None -> false
  | Some matches -> List.length matches >= 2

(* The non-enumerable quantifier scan: a quantifier application over the
   integer domains (Nat, Int) in the expression tree, with the domain
   resolved through the declaration's provenance. A pure val alias follows
   its body, a parameterised pure def is instantiated with the call site's
   arguments and a let binder or lambda parameter binds locally. Quint
   refuses such a quantifier with QNT501 wherever it evaluates, so a
   declaration whose transitive body carries one is unbounded by
   construction. *)
type domain_env = (string * Ir.expr option) list

let resolve_value_decl ctx (m : Ir.module_) name =
  let own =
    List.find_opt
      (fun (d : Ir.declaration) ->
        String.equal d.Ir.name name
        && match d.Ir.kind with Ir.NonSubject _ -> false | _ -> true)
      m.Ir.declarations
  in
  match own with
  | Some d -> Some (m, d)
  | None -> (
      match namespace_lookup ctx ~visited:[] m name with
      | Some _ as found -> found
      | None ->
          List.find_map
            (fun (e : unit_decl) ->
              if String.equal e.unit_declaration.Ir.name name then
                Some (e.unit_module, e.unit_declaration)
              else None)
            (unit_scope ctx))

let resolved_node_name ctx id fallback =
  match Ir.IntMap.find_opt id ctx.Checks.program.Ir.resolution with
  | Some resolved -> resolved
  | None -> fallback

let instantiate_env env params args =
  if List.length params <> List.length args then None
  else
    Some
      (List.fold_left2
         (fun env (p : Ir.param) arg ->
           (p.Ir.param_name, Some arg) :: env)
         env params args)

(* The env-bound chain a name resolves to, followed to its terminal
   expression. A parameter or let binder binds a name to the call site's
   argument, and the argument can itself be a name bound in the same
   environment, so the chain is followed by name. Each binding for a name
   is a resolution path; the seen list is per path, so a repeated name drops
   only that path and the lookup continues with the remaining bindings. A
   chain with no surviving path is a cycle: it carries no unboundedness
   verdict and the scan reports not-unbounded, the fail-closed direction. *)
type env_bound =
  | Bound of Ir.expr  (* a terminal non-name expression to scan *)
  | Shadowed  (* bound in the env to no expression: it shadows module names *)
  | Free of string  (* not in the env: the name's own resolution rules apply *)
  | Cycle

let env_bound_chain ctx env name =
  let bindings_for n =
    List.filter_map
      (fun (k, v) -> if String.equal k n then Some v else None)
      env
  in
  let rec go n seen =
    match bindings_for n with
    | [] -> Free n
    | bindings -> try_bindings seen bindings
  and try_bindings seen bindings =
    match bindings with
    | [] -> Cycle
    | None :: _ ->
        Shadowed
        (* a lexical binder to no expression shadows the remaining bindings *)
    | Some bound :: rest -> (
        match bound with
        | Ir.Name { id; name = n2; _ } ->
            let n2 = resolved_node_name ctx id n2 in
            if List.mem n2 seen then try_bindings seen rest
            else (
              match go n2 (n2 :: seen) with
              | Cycle -> try_bindings seen rest
              | other -> other)
        | _ -> Bound bound)
  in
  go name [ name ]

let rec quantifier_unbounded ctx ~visited ~env (m : Ir.module_)
    (e : Ir.expr) =
  match e with
  | Ir.App { opcode = Ir.Other ("forall" | "exists"); args; _ } -> (
      match args with
      | domain :: rest ->
          domain_unbounded ctx ~visited ~env m domain
          || List.exists (quantifier_unbounded ctx ~visited ~env m) rest
      | [] -> false)
  | Ir.App { id; opcode = Ir.Other name; args; _ } -> (
      let target =
        match split_qualified_name name with
        | Some _ -> qualified_target ctx m name
        | None -> resolve_value_decl ctx m (resolved_node_name ctx id name)
      in
      match target with
      | Some (m', d) when not (List.mem d.Ir.decl_id visited) -> (
          let visited = d.Ir.decl_id :: visited in
          match d.Ir.body with
          | None ->
              List.exists (quantifier_unbounded ctx ~visited ~env m) args
          | Some body -> (
              let call_env =
                match instantiate_env env d.Ir.params args with
                | Some e when d.Ir.params <> [] -> e
                | _ -> env
              in
              quantifier_unbounded ctx ~visited ~env:call_env m' body
              || List.exists (quantifier_unbounded ctx ~visited ~env m) args))
      | _ -> List.exists (quantifier_unbounded ctx ~visited ~env m) args)
  | Ir.App { args; _ } ->
      List.exists (quantifier_unbounded ctx ~visited ~env m) args
  | Ir.Lambda { params; body; _ } ->
      let env =
        List.fold_left
          (fun env (p : Ir.param) -> (p.Ir.param_name, None) :: env)
          env params
      in
      quantifier_unbounded ctx ~visited ~env m body
  | Ir.Let { binder; binder_body; body; _ } ->
      quantifier_unbounded ctx ~visited ~env m binder_body
      || quantifier_unbounded ctx ~visited
           ~env:((binder, Some binder_body) :: env) m body
  | Ir.Name { id; name } -> (
      let resolved = resolved_node_name ctx id name in
      match env_bound_chain ctx env resolved with
      | Bound bound -> quantifier_unbounded ctx ~visited ~env m bound
      | Shadowed | Cycle | Free _ -> false)
  | Ir.Str _ | Ir.Int _ | Ir.Bool _ | Ir.Unknown _ -> false

and domain_unbounded ctx ~visited ~env (m : Ir.module_) (dom : Ir.expr) =
  match dom with
  | Ir.Name { id; name } -> (
      let resolved = resolved_node_name ctx id name in
      match env_bound_chain ctx env resolved with
      | Bound bound -> domain_unbounded ctx ~visited ~env m bound
      | Cycle | Shadowed -> false
      | Free resolved ->
          if String.equal resolved "Nat" || String.equal resolved "Int" then
            true
          else (
            match resolve_value_decl ctx m resolved with
            | Some (m', d) when not (List.mem d.Ir.decl_id visited) -> (
                match d.Ir.body with
                | Some body ->
                    domain_unbounded ctx
                      ~visited:(d.Ir.decl_id :: visited)
                      ~env m' body
                | None -> false)
            | _ -> false))
  | Ir.App { id; opcode = Ir.Other name; args; _ } -> (
      let target =
        match split_qualified_name name with
        | Some _ -> qualified_target ctx m name
        | None -> resolve_value_decl ctx m (resolved_node_name ctx id name)
      in
      match target with
      | Some (m', d) when not (List.mem d.Ir.decl_id visited) -> (
          let visited = d.Ir.decl_id :: visited in
          match d.Ir.body with
          | None -> false
          | Some body -> (
              match instantiate_env env d.Ir.params args with
              | Some env when d.Ir.params <> [] ->
                  quantifier_unbounded ctx ~visited ~env m' body
              | _ -> domain_unbounded ctx ~visited ~env m' body))
      | _ -> false)
  | _ -> false

(* The per-observation accounting: an observation whose own transitive body
   carries the non-enumerable quantifier is unbounded. Quint reports one
   QNT501 refusal per run - the first unbounded quantifier it evaluates -
   so a second unbounded observation's drive is refused by the first one's
   refusal. The row names the refused declaration anyway: the receipt is
   true of it, and a bounded observation still keeps the run's teeth. *)
let declaration_unbounded ctx d =
  List.exists
    (fun (item : closure_item) ->
      match item.cbody with
      | Some body ->
          quantifier_unbounded ctx ~visited:[] ~env:[] item.cmodule body
      | None -> false)
    (closure_items ctx d)

(* The reason a module's unit cannot host an invariant run - per-module truth,
   never a wording that is false for the module it describes. *)
let hostability_reason ctx =
  let inits =
    List.filter
      (fun (e : unit_decl) -> String.equal e.unit_declaration.Ir.name "init")
      (unit_scope ctx)
  in
  match inits with
  | e :: _ ->
      Printf.sprintf "its `init` is a %s declaration, not an action"
        (declaration_shape e.unit_declaration)
  | [] -> "its audited unit has no `init` action"

(* The usage diagnostic for a supplied name nothing in the file can drive: it
   names the module being audited and the reason it fails hostability -
   per-module truth, never a wording that is false for the module it
   describes (a module that declares the name does not lack it; it lacks the
   drive). *)
let hostability_usage ctx name =
  Printf.sprintf
    "`--invariant=%s` cannot be evaluated: module `%s` cannot host an invariant \
     run (%s)"
    name (module_name ctx) (hostability_reason ctx)

(* Whether this module's audited unit hosts the name as an evaluable
   invariant - the same resolution the drive executes (module-local names
   first, then the unit scope). *)
let unit_provides ctx name =
  match invariant_decl ctx name with Ok _ -> true | Error _ -> false

(* Whether ANY module of the file hosts the name in its own audited unit's
   scope AND can drive it - the per-unit drive reads it:
   a module whose only relationship to a supplied name is not hosting it skips
   the name instead of vetoing the run whenever a drivable unit of the file
   hosts it. When no drivable unit hosts the name, nothing in the file can
   evaluate it and the contracted usage error stays reachable, exactly where
   it always was (a supplied name is never silently dropped). *)
let program_provides ctx name =
  List.exists
    (fun (m : Ir.module_) ->
      let sctx =
        Checks.
          {
            program = ctx.Checks.program;
            module_ = m;
            symbols =
              Symbols.build
                ~resolution:ctx.Checks.program.Ir.resolution m;
          }
      in
      unit_provides sctx name && module_can_drive sctx)
    ctx.Checks.program.Ir.modules

(* ---- QL007 RUN half ------------------------------------------------------ *)

type init_state =
  | Init_true
  | Init_false of string
  | Init_error of string
  | Init_observation_skipped of Ir.declaration

let first_line_with text prefix =
  String.split_on_char '\n' text
  |> List.find_opt (fun line ->
         String.starts_with ~prefix (String.trim line))
  |> Option.map String.trim

(* A run that quint refused to execute (a QNT-coded refusal or a runtime
   [error] line) produced no verdict: analysis-incomplete, never a violation. *)
let run_error_line text =
  match Runner.first_qnt_error_line text with
  | Some line -> Some line
  | None -> first_line_with text "[error]"

let init_detail text =
  match Runner.first_qnt_error_line text with
  | Some line -> line
  | None -> (
      match first_line_with text "error: Runtime error" with
      | Some _ -> "init raised a runtime error"
      | None -> "init returns false")

let classify_init_text ctx text =
  match init_observation_skip ctx text with
  | Some d -> Init_observation_skipped d
  | None ->
      if Runner.contains text "Runtime error" || Runner.has_qnt_error text
      then Init_error (init_detail text)
      else if Runner.contains text "Invariant violated" then
        Init_false "init returns false"
      else Init_false "init returns false (counterexample print crashed)"

(* Under 0.34 the init run drives `--no-invariant`: an invariant of the
   audited unit auto-checked at init is the driven checks' fact (QL010), never
   a false QL007, and QL007 can only fire on a genuine init failure. *)
let init_evidence options ctx ~no_invariant =
  let spec = spec_path ctx and main = module_name ctx in
  let run verbosity =
    Runner.run_init ~quint:options.quint ~spec_path:spec ~module_name:main
      ~pins:options.pins ~verbosity ~no_invariant
  in
  let probe_zero () =
    let v0 = run 0 in
    match v0.Runner.verdict with
    | Run_disc.Failed -> Ok (classify_init_text ctx (Runner.output_text v0))
    | Run_disc.Passed ->
        run_failed "QL007 init"
          "the level-1 run crashed but the level-0 run reports success; the init verdict is ambiguous"
    | Run_disc.Did_not_run ->
        run_failed "QL007 init"
          (Printf.sprintf
             "the init run did not complete (timed_out=%b, output=%d bytes)"
             v0.facts.Run_disc.timed_out
             (String.length (String.trim (Runner.output_text v0))))
  in
  let v1 = run 1 in
  match v1.Runner.verdict with
  | Run_disc.Passed -> Ok Init_true
  | Run_disc.Failed ->
      let text = Runner.output_text v1 in
      if
        init_observation_skip ctx text <> None
        || Runner.contains text "Runtime error" || Runner.has_qnt_error text
      then Ok (classify_init_text ctx text)
      else if Runner.contains text "Invariant violated" then
        Ok (Init_false "init returns false")
      else probe_zero ()
  | Run_disc.Did_not_run -> probe_zero ()

(* ---- QL004 --------------------------------------------------------------- *)

let tmp_prefix () =
  let base = Filename.temp_file "quint-audit-itf-" ".json" in
  Sys.remove base;
  base

let itf_paths prefix n =
  List.filter_map
    (fun i ->
      let path = prefix ^ string_of_int i ^ ".itf.json" in
      if Sys.file_exists path then Some (i, path) else None)
    (List.init n (fun i -> i))

let cleanup paths = List.iter (fun p -> try Sys.remove p with Sys_error _ -> ()) paths

(* The audited unit is the entry module plus its imports (README, Reading the
   report), so quint's auto-check can name an invariant the module under audit
   does not declare. The attribution says where the declaration lives: the
   module under audit, a module of the audited unit or a name the unit's own
   IR cannot resolve. *)
type attribution_scope = Local | Imported of string | Unresolved

let auto_check_wording ~drive_label scope name =
  match scope with
  | Local ->
      Printf.sprintf
        "declared invariant `%s` is violated at the initial state (auto-checked by quint %s)"
        name drive_label
  | Imported declaring_module ->
      Printf.sprintf
        "invariant `%s` (imported from %s) is violated at the initial state (auto-checked by quint %s)"
        name declaring_module drive_label
  | Unresolved ->
      Printf.sprintf
        "an invariant of the audited unit is violated at the initial state (auto-checked by quint %s): %s"
        drive_label name

(* The declaration a name resolves to in the audited unit's IR - the module
   under audit plus its unqualified imports - with the module that declares
   it. A same-named declaration of any other program module is never the
   attribution: the drive for the module under audit cannot execute it, so it
   is not a declaration that was checked. The module-local lookup is tried
   first so a local declaration keeps its local attribution. *)
let invariant_declaration_in_unit ctx name =
  let qualifies (d : Ir.declaration) =
    d.Ir.kind = Ir.Def && d.Ir.qualifier = Some Ir.Invariant && d.Ir.name = name
  in
  let rec go = function
    | [] -> None
    | (e : unit_decl) :: rest -> (
        if qualifies e.unit_declaration then
          Some (e.unit_module, e.unit_declaration)
        else go rest)
  in
  go (unit_scope ctx)

let attribution_scope ctx name =
  match decl_of ctx name with
  | Some (d : Ir.declaration)
    when d.Ir.kind = Ir.Def && d.Ir.qualifier = Some Ir.Invariant ->
      `Local d
  | _ -> (
      match invariant_declaration_in_unit ctx name with
      | Some ((m : Ir.module_), d) -> `Imported (m.Ir.module_name, d)
      | None -> `Unresolved)

(* The auto-check failure attribution: a completed driven run whose output
   carries the `[violation] ... Invariant violated` shape names the violated
   DECLARED invariants - never a witness failure and never a false init
   failure. The message names the drive label the run took and, for
   an imported declaration, the module it came from. Each entry carries the
   invariant name so [run] can keep one verdict row per declaration across the
   drives. *)
let auto_invariant_attributions ctx ~drive_label text =
  List.map
    (fun name ->
      let message, declaration =
        match attribution_scope ctx name with
        | `Local d -> (auto_check_wording ~drive_label Local name, Some d)
        | `Imported (declaring_module, d) ->
            ( auto_check_wording ~drive_label (Imported declaring_module) name,
              Some d )
        | `Unresolved -> (auto_check_wording ~drive_label Unresolved name, None)
      in
      let finding =
        match declaration with
        | Some (d : Ir.declaration) ->
            Checks.decl_finding ctx Finding.QL010 Finding.Fail d message
              (Some "fix the init action or the invariant")
        | None ->
            Checks.module_finding ctx Finding.QL010 Finding.Fail message
              (Some "fix the init action or the invariant")
      in
      (name, finding))
    (Runner.violated_invariant_names text)

(* The declarations a drive can evaluate at init: a nullary `invariant` with a
   body. *)
let evaluable_invariant (d : Ir.declaration) =
  d.Ir.kind = Ir.Def
  && d.Ir.qualifier = Some Ir.Invariant
  && d.Ir.params = []
  && Option.is_some d.Ir.body

(* The audited unit's invariant census: every evaluable declaration the unit's
   name scope provides - the entry module's own names and the names its
   unqualified imports and their re-exports provide, the same scope the
   supplied `--invariant` resolution searches and the drive executes. The
   not-evaluated note is exact only against this scope (README, the QL010
   wording). *)
let unit_invariant_decls ctx =
  List.filter_map
    (fun (e : unit_decl) ->
      if evaluable_invariant e.unit_declaration then Some e.unit_declaration
      else None)
    (unit_scope ctx)

(* Where a QL010 pass row's declaration lives: the module under audit, an
   unqualified import of the audited unit or a name the unit's own IR cannot
   resolve. The drive can only execute the first two, so a same-named
   declaration of any other program module is never the attribution; when the
   unit cannot resolve the name the row says so explicitly (README, the pass
   sentence). *)
type evaluation_origin = Entry | Unit_import of string | Unresolved

(* A declaration the QL010 pass row names: its name and the module it came
   from. *)
type evaluated = { evaluated_name : string; origin : evaluation_origin }

let origin_of_checked ctx name =
  match decl_of ctx name with
  | Some (d : Ir.declaration)
    when d.Ir.kind = Ir.Def && d.Ir.qualifier = Some Ir.Invariant ->
      Entry
  | _ -> (
      match invariant_declaration_in_unit ctx name with
      | Some ((m : Ir.module_), _) -> Unit_import m.Ir.module_name
      | None -> Unresolved)

let evaluated_of_checked ctx names =
  List.map
    (fun name -> { evaluated_name = name; origin = origin_of_checked ctx name })
    names

let evaluated_of_supplied ctx passes =
  List.map
    (fun (declaring_module, (d : Ir.declaration)) ->
      {
        evaluated_name = d.Ir.name;
        origin =
          (if declaring_module = module_name ctx then Entry
           else Unit_import declaring_module);
      })
    passes

(* One entry per declaration, keeping the first reading. *)
let merge_evaluated first second =
  let seen = Hashtbl.create 8 in
  List.filter
    (fun e ->
      if Hashtbl.mem seen e.evaluated_name then false
      else begin
        Hashtbl.add seen e.evaluated_name ();
        true
      end)
    (first @ second)

(* The pass reading for a set a drive evaluated and found holding at the
   initial state: every declaration is named with its declaring module. The
   auto-check attribution is appended only when the auto-check evaluated every
   named declaration - a supplied `--invariant` pass is not the auto-check's
   reading. *)
let auto_check_pass_message ~drive_label ~auto_checked evaluated =
  let rendered =
    List.map
      (fun e ->
        match e.origin with
        | Entry -> Printf.sprintf "`%s`" e.evaluated_name
        | Unit_import m ->
            Printf.sprintf "`%s` (imported from %s)" e.evaluated_name m
        | Unresolved ->
            Printf.sprintf "`%s` (declaring module not resolved)"
              e.evaluated_name)
      evaluated
  in
  let names =
    match rendered with
    | [ one ] -> Printf.sprintf "invariant %s holds" one
    | _ -> Printf.sprintf "invariants %s hold" (String.concat ", " rendered)
  in
  let attribution =
    if auto_checked then
      Printf.sprintf " (auto-checked by quint %s)" drive_label
    else ""
  in
  Printf.sprintf "%s at the initial state%s" names attribution

(* The unconditional 0.34 attribution: quint auto-checks the declared
   invariants on any driven run without `--no-invariant`. The init evidence
   run itself carries that flag (QL007's separation), so QL010 asks its
   question with its own init run - independent of the witness candidates and
   of any `--invariant` the caller supplied. A run that fails without naming
   a violated invariant is analysis-incomplete (exit 2), never a silent
   absence. *)
let auto_check_at_init options ctx ~drive_label =
  let inv =
    Runner.run_init ~quint:options.quint ~spec_path:(spec_path ctx)
      ~module_name:(module_name ctx) ~pins:options.pins ~verbosity:2
      ~no_invariant:false
  in
  match inv.Runner.verdict with
  | Run_disc.Did_not_run ->
      run_failed "QL010 auto-check"
        "the declared-invariant auto-check run did not complete"
  | Run_disc.Passed ->
      Ok ([], Runner.checked_invariant_names (Runner.output_text inv))
  | Run_disc.Failed -> (
      let text = Runner.output_text inv in
      match init_observation_skip ctx text with
      | Some d ->
          Ok
            ( [
                ( d.Ir.name,
                  Checks.decl_finding ctx Finding.QL010 Finding.Info d
                    (init_observation_skip_message d.Ir.name) None );
              ],
              [] )
      | None -> (
          match auto_invariant_attributions ctx ~drive_label text with
          | _ :: _ as attributed -> Ok (attributed, [])
          | [] ->
              run_failed "QL010 auto-check"
                (Printf.sprintf
                   "the declared-invariant auto-check run failed without naming a violated invariant: %s"
                   (Option.value ~default:"no error line" (run_error_line text)))))

(* The sampled action-coverage run, shared by both drives: the ITF traces
   are decoded and every leaf action not observed in the sample is
   disclosed. A coverage run that did not complete, or one whose evidence
   cannot be decoded, is analysis-incomplete (exit 2), never zero
   coverage. *)
let action_coverage options ctx =
  let prefix = tmp_prefix () in
  let coverage =
    Runner.run_coverage ~quint:options.quint ~spec_path:(spec_path ctx)
      ~module_name:(module_name ctx) ~pins:options.pins ~out_prefix:prefix
  in
  match coverage.Runner.verdict with
  | Run_disc.Did_not_run ->
      run_failed "QL004 action coverage"
        "the sampled coverage run did not complete"
  | Run_disc.Failed -> (
      let text = Runner.output_text coverage in
      match init_observation_skip ctx text with
      | Some d ->
          Ok
            [
              Checks.decl_finding ctx Finding.QL004 Finding.Info d
                (action_coverage_skip_message d.Ir.name) None;
            ]
      | None ->
          Ok
            [
              Checks.module_finding ctx Finding.QL004 Finding.Warn
                "the sampled coverage run failed; action coverage is unknown"
                None;
            ])
  | Run_disc.Passed ->
      let paths = itf_paths prefix options.pins.Runner.max_samples in
      if paths = [] then
        (* Quint exited 0 but wrote no ITF files: the coverage
           analysis has no evidence and did not complete:
           exit 2, never a warn-only report. *)
        run_failed "QL004 action coverage"
          "the coverage run wrote no ITF evidence; action coverage was not analysed"
      else
      let decoded =
        List.map (fun (index, path) -> (index, Runner.itf_trace path)) paths
      in
      cleanup (List.map snd paths);
      (match List.find_opt (function _, Error _ -> true | _ -> false) decoded with
       | Some (index, Error reason) ->
           (* ITF files that exist but cannot be decoded are
              incomplete evidence. Treating them as zero observed
              actions would report every leaf action as unexercised
              (analysis-incomplete, exit 2). Name the evidence by its
              {seq} role, never by the absolute path - the path carries
              the per-run random temp name, so two identical runs would
              differ. *)
           run_failed "QL004 action coverage"
             (Printf.sprintf
                "the coverage ITF evidence for trace %d could not be decoded (%s); action coverage was not analysed"
                index reason)
       | _ ->
       let traces =
         List.filter_map
           (function _, Ok (trace : Runner.itf_trace) -> Some trace | _ -> None)
           decoded
       in
       let observed =
         List.sort_uniq String.compare
           (List.concat_map
              (fun (trace : Runner.itf_trace) -> trace.Runner.actions)
              traces)
       in
       let analysed_files = List.length traces in
       let analysed_states =
         List.fold_left
           (fun n (trace : Runner.itf_trace) -> n + trace.Runner.states)
           0 traces
       in
       (* The coverage verdict is about OBSERVED
          STATES. A decodable trace whose states carry no state object
          is not evidence: five such files must never read as complete
          coverage (analysis-incomplete, exit 2). *)
       if analysed_states = 0 then
         run_failed "QL004 action coverage"
           (Printf.sprintf
              "the coverage ITF evidence carried no observed states (read %d ITF trace files, 0 states); action coverage was not analysed"
              analysed_files)
       else
       (* Only a trace that contributed states is analysed evidence; an
          empty trace must not satisfy the partial-evidence gate. *)
       let evidence_files =
         List.length
           (List.filter
              (fun (trace : Runner.itf_trace) -> trace.Runner.states > 0)
              traces)
       in
       let evidence_note =
         (* A partial ITF set is analysed, and the report says how
            much evidence was read. *)
         if evidence_files < options.pins.Runner.max_samples then
           [
             Checks.module_finding ctx Finding.QL004 Finding.Info
               (Printf.sprintf
                  "partial ITF evidence: analysed %d of %d sampled trace files (%d states)"
                  evidence_files options.pins.Runner.max_samples
                  analysed_states)
               None;
           ]
         else []
       in
       (* A file mixing accepted and refused states discloses the
          refused count. File-level counts alone would hide it. *)
       let refused_states =
         List.fold_left
           (fun n (trace : Runner.itf_trace) -> n + trace.Runner.refused)
           0 traces
       in
       let refused_note =
         if refused_states > 0 then
           [
             Checks.module_finding ctx Finding.QL004 Finding.Info
               (Printf.sprintf
                  "refused %d ITF state entries as shells (not state reads); the accepted states were analysed"
                  refused_states)
               None;
           ]
         else []
       in
       let leaf =
         Checks.actions ctx
         |> List.filter (fun (d : Ir.declaration) ->
                d.Ir.name <> "init" && d.Ir.name <> "step"
                && not (Checks.is_composer ctx d))
       in
       let uncovered =
         List.filter_map
           (fun (d : Ir.declaration) ->
             if List.mem d.Ir.name observed then None
             else
               Some
                 (Checks.decl_finding ctx Finding.QL004 Finding.Warn d
                    (Printf.sprintf
                       "action `%s` was not exercised in %d sampled traces (analysed %d of %d ITF trace files, %d states; sampled coverage, not proof of unreachability)"
                       d.Ir.name options.pins.Runner.max_samples
                       evidence_files options.pins.Runner.max_samples
                       analysed_states)
                    (Some "raise --max-samples/--max-steps or gate the action")))
           leaf
       in
       Ok (evidence_note @ refused_note @ uncovered))

(* The QL004 observation drive (quint 0.34 and later): one invocation per
   candidate, the `Observations:` block parsed for the count, and the
   count-to-finding rule of the spec's drive section. *)
let check_observation_drive options ctx candidates =
  let rec go acc = function
    | [] -> Ok (List.rev acc)
    | (d : Ir.declaration) :: rest -> (
        let inv =
          Runner.run_observation ~quint:options.quint
            ~spec_path:(spec_path ctx) ~module_name:(module_name ctx)
            ~pins:options.pins ~name:d.Ir.name
        in
        match inv.Runner.verdict with
        | Run_disc.Did_not_run ->
            run_failed "QL004 observations"
              "the observation run did not complete (timeout, crash or empty output)"
        | Run_disc.Failed | Run_disc.Passed -> (
            let text = Runner.output_text inv in
            let counts = Runner.parse_observation_counts text in
            (* A completed run never exits 2 whatever the version: an absent
               count line is the check's red. A run quint refused to execute
               (a QNT-coded refusal or a runtime [error] line) is
               analysis-incomplete. *)
            let counted =
              List.exists (fun (name, _, _) -> name = d.Ir.name) counts
            in
            if (not counted) && drive_skip_refusal ctx d text then
              go
                (Checks.decl_finding ctx Finding.QL004 Finding.Info d
                   (observation_skip_message d.Ir.name)
                   None
                :: acc)
                rest
            else if (not counted) && ambiguous_drive_refusal ctx d text then
              run_failed "QL004 observations"
                (Printf.sprintf
                   "the observation run for `%s` did not execute: the refusal location falls inside two candidate spans (ambiguous tie fails closed)"
                   d.Ir.name)
            else if
              (not counted)
              && Runner.non_enumerable_refusal text <> None
              && declaration_unbounded ctx d
            then
              go
                (Checks.decl_finding ctx Finding.QL004 Finding.Info d
                   (observation_skip_message d.Ir.name)
                   None
                :: acc)
                rest
            else if (not counted) && run_error_line text <> None then
              run_failed "QL004 observations"
                (Printf.sprintf
                   "the observation run for `%s` did not execute: %s"
                   d.Ir.name (Option.value ~default:"no error line" (run_error_line text)))
            else if not counted then
              go
                (Checks.decl_finding ctx Finding.QL004 Finding.Fail d
                   (Printf.sprintf
                      "no observation count reported for `%s`"
                      d.Ir.name)
                   None
                :: acc)
                rest
            else
              let finding =
                List.find_opt
                  (fun (name, _, _) -> name = d.Ir.name)
                  counts
                |> function
                | Some (_, 0, explored) ->
                    Some
                      (Checks.decl_finding ctx Finding.QL004 Finding.Fail d
                         (Printf.sprintf
                            "observation `%s` was reached in 0 of %d sampled traces (dead or not evaluated)"
                            d.Ir.name explored)
                         (Some
                            "zero also covers a false init, no executed step and a deadlock; check the init run first"))
                | _ -> None
              in
              go (Option.to_list finding @ acc) rest))
  in
  let* candidate_findings = go [] candidates in
  let* coverage_findings = action_coverage options ctx in
  Ok (candidate_findings @ coverage_findings)

let check_witnesses options ctx ~init_ok ~observation_drive candidates =
  match candidates with
  | [] ->
      Ok
        [
          Checks.module_finding ctx Finding.QL004 Finding.Fail
            "no state-reading val or observation declaration can serve as a witness"
            (Some
               "add a `val` over the model state; a witness counts how many sampled traces reach it");
        ]
  | _ when not init_ok ->
      Ok
        [
          Checks.module_finding ctx Finding.QL004 Finding.Warn
            "init did not establish a state; witness trace counts were not sampled"
            None;
        ]
  | _ when observation_drive -> check_observation_drive options ctx candidates
  | _ ->
      let names = List.map (fun (d : Ir.declaration) -> d.Ir.name) candidates in
      let inv =
        Runner.run_witnesses ~quint:options.quint ~spec_path:(spec_path ctx)
          ~module_name:(module_name ctx) ~pins:options.pins ~witnesses:names
      in
      (match inv.Runner.verdict with
      | Run_disc.Did_not_run ->
          run_failed "QL004 witnesses"
            "the witness run did not complete (timeout, crash or empty output)"
      | Run_disc.Failed ->
          Ok
            [
              Checks.module_finding ctx Finding.QL004 Finding.Fail
                (Printf.sprintf "the witness run failed: %s"
                   (match
                      first_line_with (Runner.output_text inv) "[violation]"
                    with
                   | Some line -> line
                   | None -> "no failure summary"))
                None;
            ]
      | Run_disc.Passed -> (
          let counts = Runner.parse_witness_counts (Runner.output_text inv) in
          let count_of name =
            List.find_opt (fun (candidate, _, _) -> candidate = name) counts
            |> Option.map (fun (_, witnessed, explored) -> (witnessed, explored))
          in
          let witness_findings =
            List.filter_map
              (fun (d : Ir.declaration) ->
                match count_of d.Ir.name with
                | None ->
                    Some
                      (Checks.decl_finding ctx Finding.QL004 Finding.Fail d
                         (Printf.sprintf
                            "no witness count reported for `%s`" d.Ir.name)
                         None)
                | Some (0, explored) ->
                    Some
                      (Checks.decl_finding ctx Finding.QL004 Finding.Fail d
                         (Printf.sprintf
                            "witness `%s` was reached in 0 of %d sampled traces (dead or not evaluated)"
                            d.Ir.name explored)
                         (Some
                            "zero also covers a false init, no executed step and a deadlock; check the init run first"))
                | Some (_n, _explored) -> None)
              candidates
          in
          let* coverage_findings = action_coverage options ctx in
          Ok (witness_findings @ coverage_findings)))

(* ---- QL010 and QL011 ----------------------------------------------------- *)

let state_text text =
  match List.rev (Runner.parse_states text) with
  | (_, state) :: _ when state <> "" -> state
  | _ -> "(state not printed)"

(* One declaration, one verdict row: a declared invariant can be reached by
   both the supplied-invariant drive and quint's own auto-check. The supplied
   drive's finding carries the counterexample state, so it wins; the duplicate
   is dropped, never added to the row as a second issue. *)
let dedupe_ql010 named =
  let seen = Hashtbl.create 8 in
  List.filter
    (fun (name, (f : Finding.finding)) ->
      let key =
        Printf.sprintf "%s|%d|%d|%s" f.Finding.source
          f.Finding.location.Ir.start_pos.Ir.index
          f.Finding.location.Ir.end_pos.Ir.index name
      in
      if Hashtbl.mem seen key then false
      else begin
        Hashtbl.add seen key ();
        true
      end)
    named

(* QL010's verdict. On the 0.34 drive the audited unit's invariants are
   auto-checked unconditionally (with or without witness candidates, with or
   without supplied `--invariant` names): a violated declaration is a named
   QL010 fail, and the not-evaluated note never shares the report with that
   failure. A set the auto-check or a supplied name evaluated and passed is
   named, with its declaring modules, whenever every declaration in it is
   imported: an imported-only set would otherwise pass naming nothing,
   and that holds whether or not a name was supplied. The note belongs to the
   runs that evaluated nothing: under 0.33, and under 0.34 for an audited unit
   whose invariant census - the entry module plus its unqualified imports -
   holds no evaluable declaration. A mixed failure/pass report names no pass
   set: the failure rows are the QL010 reading. *)
let check_hold_at_init options ctx invariants ~drive ~drive_label
    ~supplied_note =
  let* auto, checked =
    if drive then auto_check_at_init options ctx ~drive_label else Ok ([], [])
  in
  let note =
    ( "",
      Checks.module_finding ctx Finding.QL010 Finding.Warn
        (match supplied_note with
        | Some text -> text
        | None -> "no `--invariant` declaration was supplied; QL010 was not evaluated")
        None )
  in
  let pass_rows evaluated ~auto_checked =
    let imported_only =
      evaluated <> [] && List.for_all (fun e -> e.origin <> Entry) evaluated
    in
    if imported_only then
      [
        ( "",
          Checks.module_finding ctx Finding.QL010 Finding.Info
            (auto_check_pass_message ~drive_label ~auto_checked evaluated)
            None );
      ]
    else []
  in
  let auto_evaluated = evaluated_of_checked ctx checked in
  if invariants = [] then
    match auto with
    | _ :: _ -> Ok auto
    | [] ->
        if not drive then Ok [ note ]
        else if auto_evaluated = [] then
          if unit_invariant_decls ctx = [] then Ok [ note ] else Ok []
        else Ok (pass_rows auto_evaluated ~auto_checked:true)
  else
    let rec go acc passes = function
      | [] -> Ok (dedupe_ql010 (List.rev acc @ auto), List.rev passes)
      | (declaring_module, d) :: rest -> (
          let inv =
            Runner.run_invariant ~quint:options.quint
              ~spec_path:(spec_path ctx) ~module_name:(module_name ctx)
              ~pins:options.pins ~invariant:d.Ir.name ~verbosity:2 ~max_steps:0
              ~max_samples:1 ~mbt:false
          in
          match inv.Runner.verdict with
          | Run_disc.Passed -> go acc ((declaring_module, d) :: passes) rest
          | Run_disc.Failed -> (
              let text = Runner.output_text inv in
              if drive_skip_refusal ctx d text then
                let finding =
                  Checks.decl_finding ctx Finding.QL010 Finding.Info d
                    (observation_skip_message d.Ir.name) None
                in
                go ((d.Ir.name, finding) :: acc) passes rest
              else (
              match run_error_line text with
              | Some line ->
                  run_failed "QL010"
                    (Printf.sprintf
                       "the invariant run for `%s` did not execute: %s"
                       d.Ir.name line)
              | None ->
                  let message =
                    if declaring_module = module_name ctx then
                      Printf.sprintf
                        "invariant `%s` is false at the initial state: %s"
                        d.Ir.name (state_text (Runner.output_text inv))
                    else
                      Printf.sprintf
                        "invariant `%s` (imported from %s) is false at the initial state: %s"
                        d.Ir.name declaring_module
                        (state_text (Runner.output_text inv))
                  in
                  let finding =
                    Checks.decl_finding ctx Finding.QL010 Finding.Fail d message
                      (Some "fix the init action or the invariant")
                  in
                  go ((d.Ir.name, finding) :: acc) passes rest))
          | Run_disc.Did_not_run ->
              run_failed "QL010" "an invariant run at init did not complete")
    in
    let* failures, passes = go [] [] invariants in
    let evaluated =
      merge_evaluated auto_evaluated (evaluated_of_supplied ctx passes)
    in
    let auto_checked =
      evaluated <> []
      && List.for_all
           (fun e -> List.mem e.evaluated_name checked)
           evaluated
    in
    let rows =
      if failures = [] && auto = [] then
        pass_rows evaluated ~auto_checked
      else []
    in
    Ok (failures @ rows)

let check_after_actions options ctx invariants ~supplied_note =
  if invariants = [] then
    Ok
      [
        Checks.module_finding ctx Finding.QL011 Finding.Warn
          (match supplied_note with
          | Some text -> text
          | None -> "no `--invariant` declaration was supplied; QL011 was not evaluated")
          None;
      ]
  else
  let rec go acc = function
    | [] -> Ok (List.rev acc)
    | (declaring_module, d) :: rest -> (
        let inv =
          Runner.run_invariant ~quint:options.quint
            ~spec_path:(spec_path ctx) ~module_name:(module_name ctx)
            ~pins:options.pins ~invariant:d.Ir.name ~verbosity:3
            ~max_steps:options.pins.Runner.max_steps
            ~max_samples:options.pins.Runner.max_samples ~mbt:true
        in
        match inv.Runner.verdict with
        | Run_disc.Passed -> go acc rest
        | Run_disc.Failed -> (
            let text = Runner.output_text inv in
            if drive_skip_refusal ctx d text then
              let finding =
                Checks.decl_finding ctx Finding.QL011 Finding.Info d
                  (observation_skip_message d.Ir.name) None
              in
              go (finding :: acc) rest
            else (
            match run_error_line text with
            | Some line ->
                run_failed "QL011"
                  (Printf.sprintf
                     "the invariant run for `%s` did not execute: %s"
                     d.Ir.name line)
            | None -> (
                match List.rev (Runner.parse_states text) with
                | (index, state) :: _ when index > 0 ->
                    let action =
                      match Runner.action_of_state state with
                      | Some name -> Printf.sprintf "after action `%s`" name
                      | None -> "after an action (name not attributed)"
                    in
                    let message =
                      if declaring_module = module_name ctx then
                        Printf.sprintf "invariant `%s` is violated %s: %s"
                          d.Ir.name action state
                      else
                        Printf.sprintf
                          "invariant `%s` (imported from %s) is violated %s: %s"
                          d.Ir.name declaring_module action state
                    in
                    let finding =
                      Checks.decl_finding ctx Finding.QL011 Finding.Fail d
                        message
                        (Some "this is a sampled counterexample, not a proof")
                    in
                    go (finding :: acc) rest
                | _ -> go acc rest)))
        | Run_disc.Did_not_run ->
            run_failed "QL011" "an invariant run did not complete")
  in
  go [] invariants

let sample_note options ctx =
  let seed =
    match options.pins.Runner.seed with
    | Some s -> Printf.sprintf ", seed %s" s
    | None -> ""
  in
  Checks.module_finding ctx Finding.QL011 Finding.Info
    (Printf.sprintf
       "run-driving sample: backend %s, max-samples %d, max-steps %d%s (sampled, not a proof)"
       options.pins.Runner.backend options.pins.Runner.max_samples
       options.pins.Runner.max_steps seed)
    None

let run options ctx =
  let* () =
    match snd (unit_closure ctx) with
    | None -> Ok ()
    | Some (module_, target) ->
        run_failed "audited unit"
          (Printf.sprintf
             "`export %s` in module `%s` names no module of this program"
             target module_)
  in
  let candidates = witness_candidates ctx in
  (* One rule, one fold: the unit drives the supplied names it hosts; a name a drivable unit of the file hosts is that unit's
     drive, and a name no drivable unit hosts is the contracted usage error.
     The skip note is per-module truth: the reason this unit evaluated
     nothing, never a claim about the invocation. *)
  let hosted = List.filter (unit_provides ctx) options.invariants in
  let* invariants =
    if options.invariants = [] then Ok []
    else if not (module_can_drive ctx) then
      if program_can_drive ctx then Ok []
      else
        run_failed "invariant declaration"
          (hostability_usage ctx (List.hd options.invariants))
    else if hosted = options.invariants then invariant_decls ctx hosted
    else if List.for_all (program_provides ctx) options.invariants then
      invariant_decls ctx hosted
    else
      (* A name no drivable unit of the file hosts: the pinned usage error. *)
      invariant_decls ctx options.invariants
  in
  let supplied_note =
    if options.invariants = [] then None
    else if not (module_can_drive ctx) then
      Some
        (Printf.sprintf
           "module `%s` cannot host an invariant run (%s); this run-driving \
            check was not evaluated here"
           (module_name ctx) (hostability_reason ctx))
    else if hosted = [] then
      Some
        "no supplied `--invariant` name resolves in the audited unit's scope; \
         this run-driving check was not evaluated here"
    else None
  in
  let drive_label = observed_drive ~quint:options.quint ~pins:options.pins in
  let drive = Option.is_some drive_label in
  let drive_label = Option.value ~default:"" drive_label in
  let ir_init = Checks.check_init_assignments ctx in
  let* init = init_evidence options ctx ~no_invariant:drive in
  let init_finding decl detail =
    match decl with
    | Some d ->
        [
          Checks.decl_finding ctx Finding.QL007 Finding.Fail d detail
            (Some "make the init action return true and assign every var");
        ]
    | None ->
        [ Checks.module_finding ctx Finding.QL007 Finding.Fail detail None ]
  in
  let init_finding =
    match init with
    | Init_true -> []
    | Init_false detail ->
        init_finding (decl_of ctx "init")
          (Printf.sprintf "init does not establish a state: %s" detail)
    | Init_error detail ->
        init_finding (decl_of ctx "init")
          (Printf.sprintf "init raises an error: %s" detail)
    | Init_observation_skipped d ->
        [
          Checks.decl_finding ctx Finding.QL007 Finding.Info d
            (init_observation_skip_message d.Ir.name) None;
        ]
  in
  let init_ok =
    match init with
    | Init_true | Init_observation_skipped _ -> true
    | Init_false _ | Init_error _ -> false
  in
  let* witnesses =
    check_witnesses options ctx ~init_ok ~observation_drive:drive candidates
  in
  let skipped_notes check =
    if init_ok then []
    else
      [
        Checks.module_finding ctx check Finding.Warn
          "init did not establish a state; this run-driving check was not evaluated"
          None;
      ]
  in
  let* at_init_named =
    if init_ok then
      check_hold_at_init options ctx invariants ~drive ~drive_label
        ~supplied_note
    else Ok []
  in
  let at_init =
    if init_ok then List.map snd at_init_named
    else skipped_notes Finding.QL010
  in
  let* after_actions =
    if init_ok then
      check_after_actions options ctx invariants ~supplied_note
    else Ok (skipped_notes Finding.QL011)
  in
  let note = if init_ok then [ sample_note options ctx ] else [] in
  Ok (List.concat [ ir_init; init_finding; witnesses; at_init; after_actions; note ])
