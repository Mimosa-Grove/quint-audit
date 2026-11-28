// full_auto_inv_observed - a false declared invariant with a witness
// candidate: on the 0.34 drive the auto-check fails in the observation run,
// and QL010 carries the named failure exactly once - never beside the
// "not evaluated" note. Licence: AGPLv3 - see ../../LICENSE.
module FullAutoInvObserved {
  var x: int

  val reached = x >= 0
  action init = all { x' = 0 }
  action step = any { all { x' = x + 1 } }

  invariant bad = x > 0
}
