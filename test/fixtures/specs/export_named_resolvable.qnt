// export_named_resolvable - the named re-export control: the module's only
// evaluable declaration is the one the export names, so the name-granular
// admission and quint's own resolution agree. The supplied name is evaluated
// and reported with its declaring module. Licence: AGPLv3 - see ../../LICENSE.
module ExportNamedOkLib {
  var x: int

  action init = all { x' = 0 }
  action step = any { init }

  val okname = x >= 0
}

module ExportNamedOkMid {
  import ExportNamedOkLib.*
  export ExportNamedOkLib.x
  export ExportNamedOkLib.okname
}

module ExportNamedOkEntry {
  import ExportNamedOkMid.*

  action init = all { x' = 0 }
  action step = any { init }
}
