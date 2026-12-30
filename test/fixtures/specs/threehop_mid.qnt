// threehop_mid - the first provenance hop: it imports the low module
// unqualified and re-exports it.
// Licence: AGPLv3 - see ../../LICENSE.
module ThreeHopMid {
  import ThreeHopLow.* from "./threehop_low"
  export ThreeHopLow.*
}
