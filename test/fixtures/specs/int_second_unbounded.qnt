// int_second_unbounded - the Int unbounded quantifier at the observation
// layer: the second unbounded observation takes its own named skip row through
// the accounting fallback.
// Licence: AGPLv3 - see ../../LICENSE.
module IntSecondUnbounded {
  var x: int
  observation obs = and { Nat.forall(n => x + n >= x) }
  observation obsLaw = and {
    x >= 0,
    Int.forall(n => x + n >= x)
  }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
