// local_mixed_pass - the passing set holds a local and an imported invariant.
// A mixed set contains a local declaration, so it reports a plain pass with no
// QL010 pass row (README, the pass sentence). Licence: AGPLv3 - see
// ../../LICENSE.
module LocalMixedLib {
  var y: int

  invariant libok = y >= 0
}

module LocalMixedPass {
  import LocalMixedLib.*

  var x: int

  invariant bound = x >= 0

  action init = all { x' = 0, y' = 0 }
  action step = any { init }
}
