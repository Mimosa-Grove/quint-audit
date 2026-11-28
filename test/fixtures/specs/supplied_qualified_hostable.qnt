// supplied_qualified_hostable - a drivable module declares `shared`, but the
// entry reaches it only through a qualified import, so it stays outside the
// audited unit. The entry refuses the supplied name even though another module
// in the file could host it: eligibility is the unit's, not hostability.
// Licence: AGPLv3 - see ../../LICENSE.
module SuppliedQualHostLib {
  var a: int

  val shared = a >= 0

  action init = all { a' = 0 }
  action step = any { init }
}

module SuppliedQualHost {
  import SuppliedQualHostLib

  var x: int

  action init = all { x' = 0 }
  action step = any { init }
}
