// export_named_subset - a NAMED re-export (`export Lib.okname`) admits the
// names quint resolves at the entry, never the whole library. The sibling
// `val cap` is not re-exported, so a supplied `--invariant=cap` is the usage
// error naming no invariant of the audited unit, never a run that quint
// refused to execute. The re-exported `okname` still joins the unit.
// Licence: AGPLv3 - see ../../LICENSE.
module ExportNamedLib {
  var x: int

  action init = all { x' = 0 }
  action step = any { init }

  val cap = x >= 1
  val okname = x >= 0
}

module ExportNamedMid {
  import ExportNamedLib.*
  export ExportNamedLib.x
  export ExportNamedLib.okname
}

module ExportNamedEntry {
  import ExportNamedMid.*

  action init = all { x' = 0 }
  action step = any { init }
}
