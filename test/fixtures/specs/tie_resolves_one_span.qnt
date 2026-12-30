// tie_resolves_one_span - the tie count reaches exactly one closure span when
// a geometrically overlapping neighbour stands outside the closure, so the row
// lands.
// Licence: AGPLv3 - see ../../LICENSE.
module TieResolvesOneSpan {
  var x: int
  val law = and {
    x >= 0 } val cap = and { Nat.forall(n => x + n >= x) }
  val supplied = and { x >= 0, cap }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
