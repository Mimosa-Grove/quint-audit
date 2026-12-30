// qualified_ref_entry - the supplied invariant composes a qualified reference
// to the library unbounded law.
// Licence: AGPLv3 - see ../../LICENSE.
module QualifiedEntry {
  import QualifiedLib from "./qualified_ref_lib"
  var x: int
  val supplied = and { x >= 0, QualifiedLib::lawBody }
  action init = all { x' = 0 }
  action step = any { init }
}
