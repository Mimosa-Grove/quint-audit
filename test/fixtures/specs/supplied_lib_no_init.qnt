// supplied_lib_no_init - the library module has no `init` action to drive, so
// supplied-name resolution skips it rather than failing the whole audit; the
// entry module still resolves `safety` and reports its violation. Before the
// fix the library's unit failed to resolve the name and the report was
// suppressed with exit 2. The `invariant` declaration parses under quint 0.34
// and later. Licence: AGPLv3 - see ../../LICENSE.
module SuppliedLibNoInitLib {
  var y: int
}

module SuppliedLibNoInit {
  import SuppliedLibNoInitLib.*

  var x: int

  invariant safety = x > 0

  action init = all { x' = 0, y' = 0 }
  action step = any { init }
}
