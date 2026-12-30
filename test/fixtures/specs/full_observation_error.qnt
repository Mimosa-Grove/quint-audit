// full_observation_error - a non-QNT501 observation error class: the
// observation raises a runtime error, so the drive still refuses the run as
// analysis-incomplete (exit 2), never as a skip row.
// Licence: AGPLv3 - see ../../LICENSE.
module FullObservationError {
  var x: int
  pure def inc(v: int): int = v + 1
  val reached = x >= 0 and x < 100
  val boom = and { x == 1, x / (x - 1) == 0 }
  action init = all { x' = 0 }
  action advance = all { x' = inc(x) }
  action step = any { advance }
}
