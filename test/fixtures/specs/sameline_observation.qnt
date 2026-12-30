// sameline_observation - the line-sharing tie: a bounded observation and an
// unbounded observation share one source line, and the bounded declaration
// takes no skip row.
// Licence: AGPLv3 - see ../../LICENSE.
module SameLine {
  var x: int
  observation bounded = and { x >= 0 } observation unbounded = and { Nat.forall(n => x + n >= x) }
  action init = all { x' = 0 }
  action step = any { init }
}
