// instance_wild_supplied - the entry drives a supplied name that arrives
// through a wildcard instance import (`import M(c = 1).*`), which reaches
// names without a prefix. The name is false at the initial state, so the
// report must name the declaring module and exit 1. Licence: AGPLv3 - see
// ../../LICENSE.
module InstanceWildLib {
  const c: int
  var x: int

  val cap = x >= 1
}

module InstanceWildEntry {
  import InstanceWildLib(c = 1).*

  var y: int

  action init = all { y' = 0, x' = 0 }
  action step = any { init }
}
