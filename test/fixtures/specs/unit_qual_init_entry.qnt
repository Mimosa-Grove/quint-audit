// unit_qual_init_entry - its unit is the entry alone (a qualified import is
// outside it), so it has no `init` to drive and a supplied name is not
// evaluated here. Licence: AGPLv3 - see ../../LICENSE.
module UnitQualInitEntry {
  import UnitQualInitLib from "./unit_qual_init_lib"

  var x: int
}
