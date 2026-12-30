// co_observation_mixed - the skip row is tied to the declaration the
// refusal names: a bounded observation whose drive quint refuses because
// of an unbounded SIBLING's auto-check keeps the run's teeth. Licence:
// AGPLv3 - see ../../LICENSE.
module CoObservationMixed {
  var x: int
  observation unbounded = and { Nat.forall(n => x + n >= x) }
  observation bounded = and { x >= 0 }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
