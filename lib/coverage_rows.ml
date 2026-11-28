(** The coverage-row class rules (spec/irdecode.qnt, the disposition
    map). The single source of the classes that draw a coverage row and of
    the unowned classes the horizon registry tracks; the emission lives in
    [Checks.check_coverage_rows], which turns each rule into an [info]
    finding under the neutral QP005 label with [owner] null - the row claims
    no ownership (the ownership rule: an exemption from coverage requires a named
    check that asks the class the property question, and a check that asks
    a different question is not an owner).

    The disclosed classes: a gated property qualifier that reads a
    parameter ([pure def], [invariant], [observation]), every non-property
    qualifier ([run], a plain [def], [action] - the horizon registry's debt
    entries), an unknown qualifier, and a never-seen declaration kind. The
    rows never affect the exit code. The known non-subject kinds (const,
    var, typedef, import, instance, assume) and an unqualified [def] are
    recorded as owed rows in the READMEs, not emitted (the spec set's
    obligations table).
    Licence: AGPLv3 - see LICENSE. See README.md (Reading the report). *)

(* The unowned classes: the declaration classes whose coverage rows are the
   horizon registry's machine-checked debt entries. This list is the single
   source - the registry lint (bin/horizon_lint.ml, via Horizons) requires a
   row for each class here, and a row may only be retired when an owning
   check exists and the horizon is discharged (docs/coverage-horizons.jdn). *)
let unowned_classes = [ "run"; "plain-def"; "action" ]

(* Whether a declaration reads a parameter. The audit's arity rule is the
    spec set's: reads-a-parameter, not the presence of a parameter list. The
    symbols table resolves module-local names, so a parameter reads as a
    free name. *)
let reads_a_parameter (d : Ir.declaration) =
  d.Ir.params <> []
  && (match d.Ir.body with
      | None -> false
      | Some body ->
          let refs = Symbols.referenced body in
          List.exists
            (fun (p : Ir.param) ->
              List.exists
                (fun (name, _) -> String.equal name p.Ir.param_name)
                refs.Symbols.refs)
            d.Ir.params)

(* The class a declaration's coverage row names, when one is required. The
   gated property qualifiers draw a row only when the declaration reads a
   parameter (the reads-a-parameter classification rule shared with the spec
   set); the plain val forms are admitted at any arity and draw none. *)
let coverage_class (d : Ir.declaration) =
  match d.Ir.kind with
  | Ir.NonSubject (Ir.Unmodelled { kind }) -> Some ("unknown-kind", kind)
  | Ir.Def -> (
      match d.Ir.qualifier with
      | Some (Ir.Val | Ir.PureVal | Ir.Temporal) -> None
      | Some (Ir.PureDef | Ir.Invariant | Ir.Observation) ->
          if reads_a_parameter d then
            Some
              ( "gated-parameterised",
                match d.Ir.qualifier with
                | Some Ir.PureDef -> "pure def"
                | Some Ir.Invariant -> "invariant"
                | _ -> "observation" )
          else None
      | Some Ir.Action -> Some ("action", "action")
      | Some Ir.Run -> Some ("run", "run")
      | Some Ir.PlainDef -> Some ("plain-def", "def")
      | Some (Ir.OtherQualifier other) -> Some ("unknown-qualifier", other)
      | None -> None (* an unqualified def: an owed row, not an emitted one *))
  | Ir.Const | Ir.Var | Ir.TypeDef
  | Ir.NonSubject (Ir.Import _ | Ir.Instance _ | Ir.Export _ | Ir.Assume _) ->
      None (* the known non-subject kinds: owed rows, not emitted ones *)

(* The row text for each class. The gated row states the classification rule
   and quint's QNT200 rejection as an upstream fact; the unowned rows name
   the ownership rule and the registry debt. *)
let row_message (d : Ir.declaration) = function
  | "gated-parameterised", noun ->
      Printf.sprintf
        "parameterised %s `%s` reads a parameter, so the nullary property \
         check does not apply; the declaration is disclosed as a coverage \
         row (quint's QNT200 rejection of the shape is an upstream fact, not \
         this row's basis; the audit reads the parse IR)"
        noun d.Ir.name
  | "run", noun | "plain-def", noun | "action", noun ->
      Printf.sprintf
        "%s declaration `%s` has no owning property check (an exemption \
         requires a named check that asks the class the property question); \
         disclosed as a coverage row and recorded as a horizon-registry debt"
        noun d.Ir.name
  | "unknown-qualifier", other ->
      Printf.sprintf
        "unknown qualifier %s on `%s`; disclosed as a coverage row, never a \
         pass"
        other d.Ir.name
  | "unknown-kind", kind ->
      Printf.sprintf
        "declaration kind %s is outside the measured set; disclosed as a \
         coverage row (state reads may be incomplete)"
        kind
  | other, _ -> other
