// full_auto_inv_no_witness - a false declared invariant and no witness or
// observation candidate: on the 0.34 drive quint's auto-check still fails,
// and the failure is QL010's own named fact. Licence: AGPLv3 - see
// ../../LICENSE.
module FullAutoInvNoWitness {
  var x: int

  action init = all { x' = 0 }
  action step = any { all { x' = x + 1 } }

  invariant bad = x > 0
}
