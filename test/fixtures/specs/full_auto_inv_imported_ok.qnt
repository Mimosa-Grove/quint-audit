// full_auto_inv_imported_ok - the audited unit's only invariant is imported
// from a library module and the 0.34 auto-check checked and passed it: the
// QL010 row is a pass naming the evaluated invariant, never the not-evaluated
// note. Licence: AGPLv3 - see ../../LICENSE.
module FullImportedLibOk {
  var y: int

  invariant libok = y >= 0
}

module FullImportedOk {
  import FullImportedLibOk.*

  var x: int

  action init = all { x' = 0, y' = 0 }
  action step = any { init }
}
