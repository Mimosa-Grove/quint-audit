// obs_param_second - the accounting scan through a parameterised pure def: the
// second observation calls the helper whose parameter carries Nat, and both
// observations take their own skip row.
// Licence: AGPLv3 - see ../../LICENSE.
module ObsParamSecond {
  var x: int
  pure def allN(p: Set[int], xv: int): bool = p.forall(n => xv + n >= xv)
  observation obs = and { Nat.forall(n => x + n >= x) }
  observation obsDef = and { x >= 0, allN(Nat, x) }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
