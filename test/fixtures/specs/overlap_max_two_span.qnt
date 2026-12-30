// overlap_max_two_span - the maximal two-span geometry with the leak inside
// the cap extent: the tie still sees two spans and fails closed.
// Licence: AGPLv3 - see ../../LICENSE.
module OverlapTwoSpanMax {
  var x: int
  val law = and { x >= 0 and x >= 0 and x >= 0 and x >= 0 and x >= 0 and x >= 0 and x >= 0 and x >= 0,
    x >= 0 } val cap = and { Nat.forall(n => x + n >= x) }
  val supplied = and { law, cap }
  action init = all { x' = 0 }
  action step = any { init }
}
