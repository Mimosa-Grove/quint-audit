// export_chain3 - a two-hop re-export chain: the entry imports the first
// intermediate unqualified, which re-exports a second, which re-exports the
// leaf. quint resolves the leaf's names at the entry, so the audited unit
// follows the chain and the supplied name is evaluated and named.
// Licence: AGPLv3 - see ../../LICENSE.
module ExportChainBaz {
  var b: int

  action init = all { b' = 0 }
  action step = any { init }

  val cap = b >= 0
}

module ExportChainLib {
  import ExportChainBaz.*
  export ExportChainBaz.*
}

module ExportChainMid {
  import ExportChainLib.*
  export ExportChainLib.*

  var c: int
}

module ExportChainEntry {
  import ExportChainMid.*
}
