(** The coverage-horizon registry: its parser and the lint that fails while
    an owner-nil row survives undischarged (the debt clock).

    The registry file (docs/coverage-horizons.jdn) records one row per
    disclosed class: its [owner] (nil while no check owns the class for the
    property question), the [horizon] condition that retires the row, and,
    once retired, the discharge evidence - the discharging check and date in
    the row itself. The lint fails (rc 1) on every failing assertion; a
    registry it cannot parse is usage-class input (rc 2), never a silent
    partial pass. Licence: AGPLv3 - see LICENSE. See README.md (Coverage
    horizons). *)

type row = {
  klass : string;
  owner : string option;
  horizon : string;
  discharged : bool;
  discharge_check : string option;
  discharge_date : string option;
}

(* ---------- the row grammar ---------- *)

(* One token of a row: a field name at a row-item position, a quoted string
    value, or a bare atom (`nil`, `true`, `false` - any other atom is rejected
    by the field rules). *)
type token = Field of string | Str of string | Atom of string

(* Tokenise a row's text (the part after its opening `{`). A quoted value is
    scanned to its closing quote, and a backslash escapes the next character:
    the value carries that character, and a quote inside the value never closes
    it. Only text outside a value opens a field name, so a field-shaped mention
    inside a value is value text and is never read as a field. A top-level
    `}` closes the row; the text after it is returned so
    the one-row-per-line rule can reject trailing content. An unclosed value is
    an error: the parse fails closed, never a silent partial row. *)
let tokenise_row text =
  let n = String.length text in
  let tokens = ref [] in
  let rest = ref None in
  let error = ref None in
  let fail msg = if !error = None then error := Some msg in
  let is_delim c = c = ' ' || c = '\t' || c = ':' || c = '"' || c = '}' in
  let i = ref 0 in
  while !error = None && !rest = None && !i < n do
    let c = text.[!i] in
    if c = ' ' || c = '\t' then incr i
    else if c = '}' then
      rest := Some (String.sub text (!i + 1) (n - !i - 1))
    else if c = '"' then begin
      let buf = Buffer.create 16 in
      let closed = ref false in
      incr i;
      while (not !closed) && !error = None && !i < n do
        if text.[!i] = '\\' then
          if !i + 1 < n then begin
            Buffer.add_char buf text.[!i + 1];
            i := !i + 2
          end
          else fail "a quoted value ends with a dangling backslash"
        else if text.[!i] = '"' then begin
          closed := true;
          incr i
        end
        else begin
          Buffer.add_char buf text.[!i];
          incr i
        end
      done;
      if !error = None then
        if !closed then tokens := Str (Buffer.contents buf) :: !tokens
        else fail "a quoted value is not closed on the row"
    end
    else if c = ':' then begin
      let start = !i + 1 in
      let j = ref start in
      while !j < n && not (is_delim text.[!j]) do
        incr j
      done;
      if !j = start then fail "a field name is empty"
      else begin
        tokens := Field (String.sub text start (!j - start)) :: !tokens;
        i := !j
      end
    end
    else begin
      let start = !i in
      let j = ref start in
      while !j < n && not (is_delim text.[!j]) do
        incr j
      done;
      tokens := Atom (String.sub text start (!j - start)) :: !tokens;
      i := !j
    end
  done;
  match !error with
  | Some msg -> Error msg
  | None -> (
      match !rest with
      | None -> Error "a registry row must close with `}`"
      | Some tail ->
          let junk = String.trim tail in
          if junk <> "" then
            Error
              "a registry line carries exactly one row (trailing content after the closing brace)"
          else Ok (List.rev !tokens))

(* The row's field assignments: each field name carries exactly one value and
    no name repeats. A duplicate is a malformed row, so a second
    :discharge-date cannot hide an invalid second value and a second :owner
    cannot override the first. A field with no value, and a
    value with no field, are malformed too. An unknown field name is carried
    and ignored: it states nothing this lint reads. *)
let fields_of_tokens tokens =
  let rec go seen acc = function
    | [] -> Ok (List.rev acc)
    | Field name :: (Str value :: rest) ->
        if List.mem name seen then
          Error (Printf.sprintf "the row carries more than one :%s" name)
        else go (name :: seen) ((name, `Str value) :: acc) rest
    | Field name :: (Atom value :: rest) ->
        if List.mem name seen then
          Error (Printf.sprintf "the row carries more than one :%s" name)
        else go (name :: seen) ((name, `Atom value) :: acc) rest
    | Field name :: _ ->
        Error (Printf.sprintf "the field :%s carries no value" name)
    | (Str _ | Atom _) :: _ -> Error "the row carries a value outside a field"
  in
  go [] [] tokens

let field_value fields name =
  match List.assoc_opt name fields with
  | Some value -> Ok value
  | None -> Error (Printf.sprintf "the row is missing :%s" name)

(* A string field's value is a quoted string: a bare atom in that slot is not a
    string, so the row is malformed rather than silently unread. *)
let string_value fields name =
  match field_value fields name with
  | Ok (`Str value) -> Ok value
  | Ok (`Atom _) ->
      Error (Printf.sprintf "the :%s value must be a quoted string" name)
  | Error e -> Error e

let optional_string fields name =
  match List.assoc_opt name fields with
  | None -> Ok None
  | Some (`Str value) -> Ok (Some value)
  | Some (`Atom _) ->
      Error (Printf.sprintf "the :%s value must be a quoted string" name)

let owner_value fields =
  match field_value fields "owner" with
  | Ok (`Atom "nil") -> Ok None
  | Ok (`Str code) -> Ok (Some code)
  | Ok (`Atom _) ->
      Error "the :owner value is neither nil nor a quoted check code"
  | Error e -> Error e

(* :discharged is an exact boolean token: `truex`, a bare `:discharged` and a
    quoted `"true"` are all malformed. *)
let discharged_value fields =
  match field_value fields "discharged" with
  | Ok (`Atom "true") -> Ok true
  | Ok (`Atom "false") -> Ok false
  | Ok (`Atom value) | Ok (`Str value) ->
      Error
        (Printf.sprintf "the :discharged value %S is neither true nor false"
           value)
  | Error e -> Error e

let parse_line line =
  let t = String.trim line in
  if t = "" || (t.[0] = '#') then Ok None
  else if not (String.starts_with ~prefix:"{:" t) then
    Error "a registry row must open with `{:`"
  else
    let body = String.sub t 1 (String.length t - 1) in
    match tokenise_row body with
    | Error e -> Error e
    | Ok tokens -> (
      match fields_of_tokens tokens with
      | Error e -> Error e
      | Ok fields -> (
        match
          ( string_value fields "class",
            owner_value fields,
            discharged_value fields,
            string_value fields "horizon",
            optional_string fields "discharge-check",
            optional_string fields "discharge-date" )
        with
        | Ok klass, Ok owner, Ok discharged, Ok horizon, Ok check, Ok date ->
            if horizon = "" then Error "the :horizon value is empty"
            else
              Ok
                (Some
                   {
                     klass;
                     owner;
                     horizon;
                     discharged;
                     discharge_check = check;
                     discharge_date = date;
                   })
        | Error e, _, _, _, _, _
        | _, Error e, _, _, _, _
        | _, _, Error e, _, _, _
        | _, _, _, Error e, _, _
        | _, _, _, _, Error e, _
        | _, _, _, _, _, Error e ->
            Error e))

let parse text =
  let rows = ref [] in
  let rec go line_no = function
    | [] -> Ok (List.rev !rows)
    | line :: rest -> (
      match parse_line line with
      | Error e ->
          Error (Printf.sprintf "registry line %d: %s" line_no e)
      | Ok None -> go (line_no + 1) rest
      | Ok (Some row) ->
          rows := row :: !rows;
          go (line_no + 1) rest)
  in
  go 1 (String.split_on_char '\n' text)

(* A calendar date in the YYYY-MM-DD shape: a real calendar day, not just
    digits in the right positions. *)
let valid_date text =
  match String.length text with
  | 10 when
      text.[4] = '-' && text.[7] = '-'
      && List.for_all
           (fun i ->
             let c = text.[i] in
             (c >= '0' && c <= '9'))
           [ 0; 1; 2; 3; 5; 6; 8; 9 ] -> (
    let year =
      int_of_string (String.sub text 0 4)
    and month = int_of_string (String.sub text 5 2)
    and day = int_of_string (String.sub text 8 2)
    in
    let leap = year mod 4 = 0 && (year mod 100 <> 0 || year mod 400 = 0) in
    let days =
      match month with
      | 1 | 3 | 5 | 7 | 8 | 10 | 12 -> 31
      | 4 | 6 | 9 | 11 -> 30
      | 2 -> if leap then 29 else 28
      | _ -> 0
    in
    month >= 1 && month <= 12 && day >= 1 && day <= days)
  | _ -> false

(* The lint. A row must exist for every unowned class the coverage rows
    disclose, and the debt clock fails an owner-nil row while its horizon is
    not discharged. A discharge claim without an owner is incoherent. The pass
    case: a row owned by a registered, owning check and discharged with
    evidence fails nothing. Two rows claiming one class fail. An owner code
    must be a registered check, and it must own the row's class for the
    property question. A discharge carries the discharging check and date in
    the row itself. *)
let check rows =
  let failures = ref [] in
  let add klass message =
    failures := (Printf.sprintf "%s: %s" klass message) :: !failures
  in
  (* one row per class *)
  List.iter
    (fun klass ->
      let claims = List.filter (fun r -> r.klass = klass) rows in
      match claims with
      | _ :: _ :: _ -> add klass "more than one row claims the class"
      | _ -> ())
    (List.sort_uniq compare (List.map (fun (r : row) -> r.klass) rows));
  (* every unowned class has a row *)
  List.iter
    (fun klass ->
      if not (List.exists (fun (r : row) -> r.klass = klass) rows) then
        add klass "the coverage row is absent")
    Coverage_rows.unowned_classes;
  (* owner, discharge and evidence checks *)
  List.iter
    (fun (r : row) ->
      match r.owner with
      | None ->
          if r.discharged then
            add r.klass "a discharge claim without an owner is incoherent"
          else add r.klass "owner is none and the horizon is not discharged"
      | Some owner ->
          if not (Check_registry.is_registered owner) then
            add r.klass
              (Printf.sprintf "owner %S is not a registered check" owner)
          else if not (Check_registry.owns owner r.klass) then
            add r.klass
              (Printf.sprintf
                 "%s is a registered check but does not own the class for the property question"
                 owner)
          else if not r.discharged then
            add r.klass "the horizon is not discharged"
          else
            let missing_check =
              Option.is_none r.discharge_check
              || r.discharge_check = Some ""
            in
            let missing_date =
              Option.is_none r.discharge_date || r.discharge_date = Some ""
            in
            if missing_check then
              add r.klass
                "the discharge claim carries no evidence: the discharging check is missing"
            else if missing_date then
              add r.klass
                "the discharge claim carries no evidence: the date is missing"
            else
              match (r.discharge_check, r.discharge_date) with
              | Some check, Some date ->
                  if not (Check_registry.is_registered check) then
                    add r.klass
                      (Printf.sprintf
                         "the discharging check %S is not a registered check" check)
                  else if not (Check_registry.owns check r.klass) then
                    add r.klass
                      (Printf.sprintf
                         "the discharging check %s does not own the class for the property question" check)
                  else if not (valid_date date) then
                    add r.klass
                      (Printf.sprintf
                         "the discharge date %S is not a calendar date" date)
              | _ -> ())
    rows;
  List.rev !failures
