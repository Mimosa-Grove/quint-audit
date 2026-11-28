// local_pass_only - the audited unit's only evaluable invariant is local and
// passes at init. A local-containing passing set reports a plain pass: no QL010
// pass row names it (README, the pass sentence). Licence: AGPLv3 - see
// ../../LICENSE.
module LocalPassOnly {
  var x: int

  invariant bound = x >= 0

  action init = all { x' = 0 }
  action step = any { init }
}
