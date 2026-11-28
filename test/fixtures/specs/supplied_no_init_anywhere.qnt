// supplied_no_init_anywhere - no module in the file has an `init` action, so
// no supplied name can be evaluated at all: resolution fails with the
// contracted usage error instead of skipping every module silently. A nullary
// `val` keeps the cell runnable under both quint pins. Licence: AGPLv3 - see
// ../../LICENSE.
module SuppliedNoInitAnywhere {
  var x: int

  val safety = x > 0

  action step = all { x' = x }
}
