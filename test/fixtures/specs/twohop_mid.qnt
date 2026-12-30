// twohop_mid - the provenance middle: the supplied invariant composes a law
// its own unqualified import provides.
// Licence: AGPLv3 - see ../../LICENSE.
module TwoHopMid {
  import TwoHopLeaf.* from "./twohop_leaf"
  val supplied = and { lawBody }
}
