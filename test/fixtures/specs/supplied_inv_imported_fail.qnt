// supplied_inv_imported_fail - a supplied --invariant names an invariant
// declared in an imported module: the supplied drive resolves over the
// audited unit, the same program scope as the 0.34 auto-check, so the
// failure is evaluated and reported naming the declaring module - never
// the module-local exit 2. The declaration is a nullary
// `val` so the cell runs under both quint pins. Licence: AGPLv3 - see
// ../../LICENSE.
module SuppliedInvLibFail {
  var y: int

  val libbad = y == 1
}

module SuppliedInvFail {
  import SuppliedInvLibFail.*

  var x: int

  action init = all { x' = 0, y' = 0 }
  action step = any { init }
}
