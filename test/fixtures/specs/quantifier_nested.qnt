// quantifier_nested - the nested-quantifier shape: a finite outer quantifier
// wraps an unbounded Nat quantifier.
// Licence: AGPLv3 - see ../../LICENSE.
module QuantNested {
  var x: int
  val law = and { x >= 0, Set(1, 2).forall(v => Nat.forall(n => x + v + n >= x)) }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
