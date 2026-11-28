// export_wild_indirect - a wildcard re-export one hop above a named one. The
// top module re-exports everything the middle module provides, and the middle
// module provides only `okname` from the leaf, so the leaf's sibling `cap`
// stays outside the audited unit: a supplied `--invariant=cap` is the usage
// error naming no invariant of the audited unit, never a run quint refused to
// execute. Licence: AGPLv3 - see ../../LICENSE.
module ExportWildIndirectLib {
  var x: int

  action init = all { x' = 0 }
  action step = any { init }

  val cap = x >= 1
  val okname = x >= 0
}

module ExportWildIndirectMid {
  import ExportWildIndirectLib.*
  export ExportWildIndirectLib.x
  export ExportWildIndirectLib.okname
}

module ExportWildIndirectTop {
  import ExportWildIndirectMid.*
  export ExportWildIndirectMid.*
}

module ExportWildIndirectEntry {
  import ExportWildIndirectTop.*

  action init = all { x' = 0 }
  action step = any { init }
}
