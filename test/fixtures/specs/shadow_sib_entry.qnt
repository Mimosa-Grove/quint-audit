// shadow_sib_entry - the sibling-import shadow entry: an imported bounded
// lawBody shadows the sibling leaf unbounded law.
// Licence: AGPLv3 - see ../../LICENSE.
module ShadowSibEntry {
  import ShadowSibMid.* from "./shadow_sib_mid"
  import ShadowSibLeafB.* from "./shadow_sib_leaf_b"
  var x: int
  action init = all { x' = 0 }
  action step = any { init }
}
