// overlap_vals_two_span - the two-span tie on the QL004 accounting fallback:
// the leaked end column puts the refusal inside two extents, and the ambiguity
// awards no row.
// Licence: AGPLv3 - see ../../LICENSE.
module OverlapValsTwoSpan {
  var x: int
  val law = and {
    x >= 0 } val cap = and { Nat.forall(n => x + n >= x) }
  val supplied = and { x >= 0, law, cap }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
