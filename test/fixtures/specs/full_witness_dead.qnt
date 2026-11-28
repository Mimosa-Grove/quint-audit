// full_witness_dead - the QL004 count-to-finding fixture: a state-reading
// witness val no sampled trace reaches, so the witness/observation count is
// zero and the check's red is a finding (exit 1), never a run error.
// Licence: AGPLv3 - see ../../LICENSE.
module FullWitnessDead {
  var x: int
  val neverTrue = x >= 100
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
