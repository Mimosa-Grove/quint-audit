(** The check registry: which registered check owns which
    declaration class for the property question.

    A check owns a class only when it interrogates that class for the
    property question (the ownership rule). QP001 owns `property` - it asks the
    property question of the admitted property subjects. The shape checks
    (QL001, QL008, QL009) ask the action-shape question, QP002 the mode
    question and QL006 the non-triviality question: none of them owns a
    class for the property question, which is how the action seam (not exempt)
    and the lint's ownership verification fit together.

    The registry is the horizon lint's oracle ([Horizons], the
    `quint-audit-horizons` CI job); the audit's own checks never consult it.
    Licence: AGPLv3 - see LICENSE. See README.md (Coverage horizons). *)

let registered : string list =
  List.map Finding.string_of_check Finding.all_checks

let is_registered check = List.mem check registered

(* Whether [check] owns [class_] for the property question. The property
   class is the checked property subjects; the unowned classes
   ([Coverage_rows.unowned_classes]) have no owner today - that debt is the
   registry's reason to exist. *)
let owns check = function
  | "property" -> check = "QP001"
  | _ -> false
