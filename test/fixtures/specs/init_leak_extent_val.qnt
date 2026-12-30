// init_leak_extent_val - the init tie counts observation spans only: a
// multi-line val whose leaked extent covers the quantifier is not a candidate.
// Licence: AGPLv3 - see ../../LICENSE.
module InitLeakExtentVal {
  var x: int
  val pad = and { x >= 0, x >= 0, x >= 0,
    x >= 0 } observation slow = and { Nat.forall(n => x + n >= x) }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
