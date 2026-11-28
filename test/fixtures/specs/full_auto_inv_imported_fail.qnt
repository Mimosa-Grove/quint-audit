// full_auto_inv_imported_fail - the audited unit's only invariant is imported
// from a library module and false: the 0.34 auto-check names it, and QL010
// attributes the finding to the audited unit naming the declaring module
// Licence: AGPLv3 - see ../../LICENSE.
module FullImportedLibFail {
  var y: int

  invariant libbad = y == 1
}

module FullImportedFail {
  import FullImportedLibFail.*

  var x: int

  action init = all { x' = 0, y' = 0 }
  action step = any { init }
}
