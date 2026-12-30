// full_observation_violated - per-observation skip: the unbounded observation
// records its skip row while a bounded unreachable observation still fails
// QL004. Licence: AGPLv3 - see ../../LICENSE.
module FullObservationViolated {
  var x: int
  pure def inc(v: int): int = v + 1
  val reached = x >= 0 and x < 100
  val deeplyTicked = x >= 100 and x < 1000
  val unboundedLaw = and { Nat.forall(n => x + n >= x) }
  action init = all { x' = 0 }
  action advance = all { x' = inc(x) }
  action step = any { advance }
}
