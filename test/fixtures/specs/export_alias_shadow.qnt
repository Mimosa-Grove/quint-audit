// export_alias_shadow - the collision: a top-level module named Q next to the
// alias Q of `import ExportShadowLib as Q` in the re-exporting module. quint
// resolves the export's Q through the module-local alias, so the audited unit
// follows the alias to ExportShadowLib and never the same-named top-level
// module; the supplied name is evaluated and named. Licence: AGPLv3 - see
// ../../LICENSE.
module Q {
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
  export Q.*
}

module ExportShadowEntry {
  import ExportShadowMid.*
}
