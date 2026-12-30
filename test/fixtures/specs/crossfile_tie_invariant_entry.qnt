// crossfile_tie_invariant_entry - the supplied-invariant cross-file tie: a
// bounded local val matches the imported observation refusal line, and the
// refusal keeps its own file.
// Licence: AGPLv3 - see ../../LICENSE.
module CollisionLawEntry {
  import CollisionLib.* from "./crossfile_tie_lib"
  var x: int
  val law = and { x >= 0 }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
