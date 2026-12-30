// shadow_sib_mid - the sibling-import shadow mid: it imports the leaf and
// composes a supplied val.
// Licence: AGPLv3 - see ../../LICENSE.
module ShadowSibMid {
  import ShadowSibLeaf.* from "./shadow_sib_leaf"
  val supplied = and { lawBody }
}
