// span_start_boundary - the span-start boundary: the quantifier starts at the
// body span first position, and the inclusive span tie accepts the refusal.
// Licence: AGPLv3 - see ../../LICENSE.
module SpanStart {
  var x: int
  val lawStart = Nat.forall(n => x + n >= x)
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
