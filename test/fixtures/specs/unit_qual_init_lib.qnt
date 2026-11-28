// unit_qual_init_lib - the `init` action is reachable only through a
// qualified import from the entry. Licence: AGPLv3 - see ../../LICENSE.
module UnitQualInitLib {
  var y: int

  action init = all { y' = 0 }
  action step = any { init }

  val shared = y >= 0
}
