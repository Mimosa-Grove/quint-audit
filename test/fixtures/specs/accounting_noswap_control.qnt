// accounting_noswap_control - the control for the swapped-argument chain: the
// same helper called with concrete arguments keeps its accounting row.
// Licence: AGPLv3 - see ../../LICENSE.
module AccountingNoSwapControl {
  var x: int
  pure def q2(a: Set[int], b: Set[int]): bool = a.exists(n => b.exists(m => n > m))
  observation obs = and { Nat.forall(n => x + n >= x) }
  observation obsSwap = and { x >= 0, q2(Nat, Int) }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
