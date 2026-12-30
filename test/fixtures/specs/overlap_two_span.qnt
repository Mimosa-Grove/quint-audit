// overlap_two_span - the two-span tie on a supplied invariant: the leaked end
// column puts the refusal inside the law and cap extents, and the tie fails
// closed.
// Licence: AGPLv3 - see ../../LICENSE.
module OverlapTwoSpan {
  var x: int
  val law = and {
    x >= 0 } val cap = and { Nat.forall(n => x + n >= x) }
  val supplied = and { law, cap }
  action init = all { x' = 0 }
  action step = any { init }
}
