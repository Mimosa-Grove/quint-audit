// obs_alias_second - the accounting scan through a pure val alias: the second
// observation quantifier ranges over the alias whose body is Int, and both
// observations take their own skip row.
// Licence: AGPLv3 - see ../../LICENSE.
module ObsAliasSecond {
  var x: int
  pure val domain: Set[int] = Int
  observation obs = and { Nat.forall(n => x + n >= x) }
  observation obsLaw = and {
    x >= 0,
    domain.forall(n => x + n >= x)
  }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
