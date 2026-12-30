// helper_routed_entry - a supplied invariant reached through an import whose
// unbounded law sits in the declaring module, so the accounting follows the
// declaration provenance.
// Licence: AGPLv3 - see ../../LICENSE.
module HelperRoutedEntry {
  import HelperRoutedLib.* from "./helper_routed_lib"
  var x: int
  val witness = and { x >= 0 }
  action init = all { x' = 0, h' = 0 }
  action step = any { init }
}
