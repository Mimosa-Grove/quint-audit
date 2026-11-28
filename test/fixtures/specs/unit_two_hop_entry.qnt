// unit_two_hop_entry - two hops from the leaf's `init`. quint does not
// re-export an import, so this unit cannot drive an init run and the supplied
// name is not evaluated here. Licence: AGPLv3 - see ../../LICENSE.
module UnitTwoHopEntry {
  import UnitTwoHopMid.* from "./unit_two_hop_mid"

  var x: int
}
