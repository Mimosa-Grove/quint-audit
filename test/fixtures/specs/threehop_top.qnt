// threehop_top - the declaring module: the supplied invariant composes the
// leaf law three import hops away.
// Licence: AGPLv3 - see ../../LICENSE.
module ThreeHopTop {
  import ThreeHopMid.* from "./threehop_mid"
  val supplied = and { lawBody }
}
