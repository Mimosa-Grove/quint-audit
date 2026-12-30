// unit_scope_entry - its own supplied val composes the unqualified imported
// unbounded law, and the unit-scope fallback resolves the reference.
// Licence: AGPLv3 - see ../../LICENSE.
module UnitScopeEntry {
  import UnitScopeLib.* from "./unit_scope_lib"
  var x: int
  val supplied = and { x >= 0, lawBody }
  action init = all { x' = 0, h' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
