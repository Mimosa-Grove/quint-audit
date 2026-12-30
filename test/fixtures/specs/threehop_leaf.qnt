// threehop_leaf - the provenance leaf three import hops from the supplied
// invariant module.
// Licence: AGPLv3 - see ../../LICENSE.
module ThreeHopLeaf {
  val lawBody = and { Nat.forall(n => n >= 0) }
}
