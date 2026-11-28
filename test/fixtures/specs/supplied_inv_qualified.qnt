// supplied_inv_qualified - the entry module reaches its declarations only
// through qualified imports (`import M`), which a quint drive for the entry
// module cannot resolve: those declarations are outside the audited unit's
// invariant set, so the QL010 row is the not-evaluated note and a supplied
// name for them is refused as naming no invariant of the audited unit. The
// declarations are nullary `val`s so the cells run under both quint pins.
// Licence: AGPLv3 - see ../../LICENSE.
module SuppliedInvQualA {
  var a: int

  val dup = a >= 0
}

module SuppliedInvQualB {
  var b: int

  val dup = b >= 0
}

module SuppliedInvQual {
  import SuppliedInvQualA
  import SuppliedInvQualB

  var x: int

  action init = all { x' = 0 }
  action step = any { init }
}
