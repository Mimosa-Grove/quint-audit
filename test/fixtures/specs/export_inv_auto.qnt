// export_inv_auto - the auto-check census and the pass row follow the
// re-export that declares the unit's only `invariant`, so the row names the
// declaring module. The declaration kind exists from quint 0.34, so the 0.33
// pins refuse the file at parse. Licence: AGPLv3 - see ../../LICENSE.
module ExportInvLib {
  var a: int

  invariant cap = a >= 0
}

module ExportInvMid {
  import ExportInvLib.*
  export ExportInvLib.*
}

module ExportInvEntry {
  import ExportInvMid.*

  var x: int

  action init = all { a' = 0, x' = 0 }
  action step = any { init }
}
