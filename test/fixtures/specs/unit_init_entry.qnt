// unit_init_entry - no declaration of its own; the whole run comes from the
// library's unqualified import. The audited unit can drive an init run, so a
// supplied name must be evaluated, never skipped with a no-name note.
// Licence: AGPLv3 - see ../../LICENSE.
module UnitInitEntry {
  import UnitInitLib.* from "./unit_init_lib"
}
