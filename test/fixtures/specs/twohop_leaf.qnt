// twohop_leaf - the provenance leaf: the unbounded law the supplied invariant
// reaches across two import hops.
// Licence: AGPLv3 - see ../../LICENSE.
module TwoHopLeaf {
  val lawBody = and { Nat.forall(n => n >= 0) }
}
