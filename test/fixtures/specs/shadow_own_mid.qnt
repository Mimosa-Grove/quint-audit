// shadow_own_mid - the shadowing mid module: it imports the leaf and composes
// a supplied val.
// Licence: AGPLv3 - see ../../LICENSE.
module ShadowOwnMid {
  import ShadowOwnLeaf.* from "./shadow_own_leaf"
  val supplied = and { lawBody }
}
