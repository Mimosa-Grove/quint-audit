// init_shared_line_observation - the init-layer tie when a bounded val shares
// the observation source line: the observation span still contains the
// refusal, so the init skip row lands.
// Licence: AGPLv3 - see ../../LICENSE.
module InitObsSharedLine {
  const C: int
  var x: int
  val pad = 1 < C observation slow = and { Nat.forall(n => x + n >= x) }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
