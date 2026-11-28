// export_alias_shadow_nonexport - the collision without a re-export. The alias
// Q stays module-local to ExportShadowMid and quint does not resolve it at the
// entry, so neither ExportShadowLib nor the top-level Q joins the audited unit
// and the entry evaluates no supplied name. Licence: AGPLv3 - see
// ../../LICENSE.
module Q {
  var q: int

  action init = all { q' = 0 }
  action step = any { init }

  val cap = false
}

module ExportShadowLib {
  var x: int

  action init = all { x' = 0 }
  action step = any { init }

  val cap = x >= 0
}

module ExportShadowMid {
  import ExportShadowLib as Q
}

module ExportShadowEntry {
  import ExportShadowMid.*
}
