// sameline_init_observation - the init-layer line-sharing tie: the bounded
// observation shares one source line with the unbounded sibling and is not a
// witness candidate.
// Licence: AGPLv3 - see ../../LICENSE.
module SameLineInit {
  var x: int
  observation bounded = and { 1 == 1 } observation unbounded = and { Nat.forall(n => x + n >= x) }
  action init = all { x' = 0 }
  action step = any { init }
}
