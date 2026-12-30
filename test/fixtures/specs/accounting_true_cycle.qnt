// accounting_true_cycle - a true parameter cycle with no alternative
// resolution: the chain carries no unboundedness verdict, and the observation
// takes no accounting row.
// Licence: AGPLv3 - see ../../LICENSE.
module AccountingTrueCycle {
  var x: int
  pure val a: Set[int] = Set(1, 2)
  pure val b: Set[int] = Set(3, 4)
  pure def q2(a: Set[int], b: Set[int]): bool = a.exists(n => b.exists(m => n > m))
  pure def chain(a: Set[int], b: Set[int]): bool = q2(b, a)
  observation obs = and { Nat.forall(n => x + n >= x) }
  observation obsCycle = and { x >= 0, chain(a, b) }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
