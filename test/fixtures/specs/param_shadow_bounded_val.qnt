// param_shadow_bounded_val - the scan binds a parameter over a module-level
// bounded val of the same name: the parameter carries the unbounded argument,
// and the bounded name resolves separately.
// Licence: AGPLv3 - see ../../LICENSE.
module ParamShadowBoundedVal {
  var x: int
  pure val D: Set[int] = Set(1, 2, 3)
  pure def allN(D: Set[int], xv: int): bool = D.forall(n => xv + n >= xv)
  observation obs = and { Nat.forall(n => x + n >= x) }
  observation obsHid = and { x >= 0, allN(Nat, x) }
  observation obsBnd = and { x >= 0, allN(D, x) }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
