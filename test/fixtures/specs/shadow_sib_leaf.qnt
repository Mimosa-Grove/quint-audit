// shadow_sib_leaf - the sibling-import shadow leaf: an unbounded law named
// lawBody.
// Licence: AGPLv3 - see ../../LICENSE.
module ShadowSibLeaf {
  val lawBody = and { Nat.forall(n => n >= 0) }
}
