// two_unbounded_observations - two unbounded observations in one module: quint
// reports one QNT501 refusal per run, and each unbounded observation takes its
// own named skip row.
// Licence: AGPLv3 - see ../../LICENSE.
module TwoUnbounded {
  var x: int
  observation obs = and { Nat.forall(n => x + n >= x) }
  observation obsLaw = and {
    x >= 0,
    Nat.forall(n => x + n >= x)
  }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
