// declared_observation_unbounded - the init-layer QNT501 skip row: quint
// auto-checks a declared observation at init, and the unbounded quantifier
// makes that init run refuse with QNT501. Licence: AGPLv3 - see ../../LICENSE.
module DeclaredObservationUnbounded {
  var x: int
  pure def inc(v: int): int = v + 1
  observation unbounded = and { Nat.forall(n => x + n >= x) }
  action init = all { x' = 0 }
  action advance = all { x' = inc(x) }
  action step = any { advance }
}
