// twohop_entry - the entry imports the middle module only, so the leaf law is
// two import hops from the entry.
// Licence: AGPLv3 - see ../../LICENSE.
module TwoHopEntry {
  import TwoHopMid.* from "./twohop_mid"
  var x: int
  action init = all { x' = 0 }
  action step = any { init }
}
