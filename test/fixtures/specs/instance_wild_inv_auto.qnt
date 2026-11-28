// instance_wild_inv_auto - the auto-check census and the pass row follow the
// wildcard instance import that declares the unit's only invariant. The
// declaration kind exists from quint 0.34, so the 0.33 pins refuse the file
// at parse. Licence: AGPLv3 - see ../../LICENSE.
module InstanceWildInvLib {
  const c: int
  var x: int

  action init = all { x' = c }
  action step = any { init }

  invariant cap = x <= c
}

module InstanceWildInvEntry {
  import InstanceWildInvLib(c = 1).*
}
