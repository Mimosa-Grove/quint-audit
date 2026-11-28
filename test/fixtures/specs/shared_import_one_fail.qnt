// shared_import_one_fail - the adjacent shape: two audited modules each import
// a library that declares the supplied name, and only one import fails. The
// units' rows never share a dedup key (different declaring files, so different
// spans), so the per-unit verdicts are `pass` and `fail` with no dedup
// interaction - the guard against overcorrecting into duplicate suppression.
// Nullary `val`s keep the cell runnable under both quint pins. Licence: AGPLv3
// - see ../../LICENSE.
module SharedImportOneFailLibBad {
  var z: int

  action init = all { z' = 0 }
  action step = any { init }

  val bad = z == 1
}

module SharedImportOneFailLibOk {
  var w: int

  action init = all { w' = 0 }
  action step = any { init }

  val bad = w == 0
}

module SharedImportOneFailA {
  import SharedImportOneFailLibBad.*
}

module SharedImportOneFailB {
  import SharedImportOneFailLibOk.*
}
