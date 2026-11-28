// supplied_inv_imported_ok - the audited unit's only invariant is imported
// from a library module and holds at the initial state. With a supplied
// --invariant naming it, the QL010 row names what was evaluated instead of a
// bare pass naming nothing (the supplied-name symmetry). Licence:
// AGPLv3 - see ../../LICENSE.
module SuppliedInvLibOk {
  var y: int

  invariant libok = y >= 0
}

module SuppliedInvOk {
  import SuppliedInvLibOk.*

  var x: int

  action init = all { x' = 0, y' = 0 }
  action step = any { init }
}
