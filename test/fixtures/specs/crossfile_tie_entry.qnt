// crossfile_tie_entry - the cross-file tie: a bounded local declaration
// matches the imported observation refusal line, and the refusal keeps its own
// file.
// Licence: AGPLv3 - see ../../LICENSE.
module CollisionEntry {
  import CollisionLib.* from "./crossfile_tie_lib"
  var x: int
  val candidate = and { x >= 0 }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
