// supplied_sibling_lacks - a drivable sibling module whose unit lacks the
// supplied name does not veto the run; the audit drives the module whose unit
// provides it (per-unit drive, per-unit report). The sibling's resolution
// refusal must never suppress the whole audit with exit 2 and no report.
// Nullary `val`s keep the cell runnable under both quint pins. Licence: AGPLv3 - see ../../LICENSE.
module SuppliedSiblingLacksLib {
  var y: int

  action init = all { y' = 0 }
  action step = any { init }
}

module SuppliedSiblingLacks {
  var x: int

  val safety = x > 0

  action init = all { x' = 0 }
  action step = any { init }
}
