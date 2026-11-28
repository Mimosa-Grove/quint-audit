// instance_wild_init - the entry declares no `init` of its own; the init it
// drives comes from the wildcard instance import, so the unit is hostable and
// a supplied name must be evaluated and named, never skipped with the
// no-name note. Licence: AGPLv3 - see ../../LICENSE.
module InstanceWildInitLib {
  const c: int
  var x: int

  action init = all { x' = c }
  action step = any { init }

  val cap = x <= c
}

module InstanceWildInitEntry {
  import InstanceWildInitLib(c = 1).*
}
