// threehop_low - the second provenance hop: it imports the leaf unqualified
// and re-exports it.
// Licence: AGPLv3 - see ../../LICENSE.
module ThreeHopLow {
  import ThreeHopLeaf.* from "./threehop_leaf"
  export ThreeHopLeaf.*
}
