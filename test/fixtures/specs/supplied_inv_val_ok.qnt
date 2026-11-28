// supplied_inv_val_ok - the audited unit's only evaluable declaration is an
// imported nullary `val`, which quint's auto-check does not check (it
// evaluates declared `invariant`s). A supplied --invariant names it and it
// holds at the initial state, so the QL010 row names what was evaluated
// instead of a bare pass naming nothing. Parses under both quint pins.
// Licence: AGPLv3 - see ../../LICENSE.
module SuppliedInvValLib {
  var y: int

  val libval = y >= 0
}

module SuppliedInvValOk {
  import SuppliedInvValLib.*

  var x: int

  action init = all { x' = 0, y' = 0 }
  action step = any { init }
}
