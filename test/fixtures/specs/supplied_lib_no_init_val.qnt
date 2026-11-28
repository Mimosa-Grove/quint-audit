// supplied_lib_no_init_val - the same shape as supplied_lib_no_init with a
// nullary `val`, so the cell runs under both quint pins. The library module
// has no `init` to drive and is skipped; the entry module evaluates the
// supplied name and reports its violation. Licence: AGPLv3 - see
// ../../LICENSE.
module SuppliedLibNoInitValLib {
  var y: int
}

module SuppliedLibNoInitVal {
  import SuppliedLibNoInitValLib.*

  var x: int

  val safety = x > 0

  action init = all { x' = 0, y' = 0 }
  action step = any { init }
}
