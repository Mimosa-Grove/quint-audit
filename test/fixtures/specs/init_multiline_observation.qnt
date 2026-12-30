// init_multiline_observation - the init-layer tie on a multi-line observation
// body: the recomputed span contains the refusal, so the init skip row lands.
// Licence: AGPLv3 - see ../../LICENSE.
module InitObsMultiline {
  var x: int
  observation slow = and {
    Nat.forall(n => x + n >= x)
  }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
