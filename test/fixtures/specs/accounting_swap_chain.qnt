// accounting_swap_chain - an unbounded observation reached through mutually
// swapped parameters: the accounting scan resolves the swap and awards the
// row.
// Licence: AGPLv3 - see ../../LICENSE.
module AccountingSwapChain {
  var x: int
  pure def q2(a: Set[int], b: Set[int]): bool = a.exists(n => b.exists(m => n > m))
  pure def swap(a: Set[int], b: Set[int]): bool = q2(b, a)
  observation obs = and { Nat.forall(n => x + n >= x) }
  observation obsSwap = and { x >= 0, swap(Nat, Int) }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
