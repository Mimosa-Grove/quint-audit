// supplied_shadow_hostability - both modules can drive and both declare
// `safety`; the unrelated sibling is drivable, so it is hostable for the name.
// The entry's supplied resolution stays module-local: its own declaration wins
// and the row carries no imported attribution. Licence: AGPLv3 - see
// ../../LICENSE.
module SuppliedShadowHostLib {
  var y: int

  invariant safety = y >= 0

  action init = all { y' = 0 }
  action step = any { init }
}

module SuppliedShadowHost {
  var x: int

  invariant safety = x > 0

  action init = all { x' = 0 }
  action step = any { init }
}
