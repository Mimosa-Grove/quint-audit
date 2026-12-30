// span_end_boundary - the span-end boundary: the unbounded quantifier sits on
// the last line of a multi-line body span, and the inclusive end-line tie
// accepts the refusal.
// Licence: AGPLv3 - see ../../LICENSE.
module SpanEdge {
  var x: int
  val law = and {
    x >= 0,
    Nat.forall(n => x + n >= x)
  }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
