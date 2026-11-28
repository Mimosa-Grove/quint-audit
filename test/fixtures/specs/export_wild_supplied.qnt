// export_wild_supplied - a supplied name declared in a library that the
// entry reaches through a re-export (`export Lib.*` in the intermediate
// module). The name is false at the initial state, so the report must name
// the declaring module and exit 1, never the usage error that claims the
// name is outside the audited unit. Licence: AGPLv3 - see ../../LICENSE.
module ExportWildLib {
  var x: int

  val cap = x >= 1
}

module ExportWildMid {
  import ExportWildLib.*
  export ExportWildLib.*
}

module ExportWildEntry {
  import ExportWildMid.*

  var y: int

  action init = all { y' = 0, x' = 0 }
  action step = any { init }
}
