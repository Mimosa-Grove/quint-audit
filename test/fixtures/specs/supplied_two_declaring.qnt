// supplied_two_declaring - the supplied name resolves in TWO drivable units:
// per-unit drive, per-unit report (the multi-unit rule). Each unit evaluates
// its own declaration; a local pass reports no row (the plain-pass rule), a
// local fail names its declaration. Nullary `val`s keep the cell runnable
// under both quint pins. Licence: AGPLv3 - see ../../LICENSE.
module SuppliedTwoDeclaringA {
  var x: int

  val safety = x >= 0

  action init = all { x' = 0 }
  action step = any { init }
}

module SuppliedTwoDeclaringB {
  var y: int

  val safety = y < 0

  action init = all { y' = 5 }
  action step = any { init }
}
