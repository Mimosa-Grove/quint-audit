// unit_two_hop_leaf - the `init` action lives here, two import hops from the
// entry. Licence: AGPLv3 - see ../../LICENSE.
module UnitTwoHopLeaf {
  var d: int

  action init = all { d' = 0 }
  action step = any { init }

  val deepok = d > 0
}
