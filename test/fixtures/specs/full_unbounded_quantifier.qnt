// full_unbounded_quantifier - the QNT501 non-enumerable skip row: the
// unbounded law quantifies over the integer domain, so quint's simulator
// refuses its observation run with QNT501. The bounded declarations still
// enumerate. Licence: AGPLv3 - see ../../LICENSE.
module FullUnboundedQuantifier {
  var x: int
  pure def inc(v: int): int = v + 1
  val bounded = x >= 0 and x < 100
  val unboundedLaw = and { Nat.forall(n => x + n >= x) }
  action init = all { x' = 0 }
  action advance = all { x' = inc(x) }
  action step = any { advance }
}
