// shadow_own_leaf - the shadowing leaf: an imported module unbounded law named
// lawBody, shadowed by a bounded name in the entry.
// Licence: AGPLv3 - see ../../LICENSE.
module ShadowOwnLeaf {
  val lawBody = and { Nat.forall(n => n >= 0) }
}
