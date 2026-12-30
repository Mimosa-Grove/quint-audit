// mixed_import_entry - the mixed-layer entry: an imported unbounded
// observation beside a bounded local observation, and the bounded one keeps
// the run failure.
// Licence: AGPLv3 - see ../../LICENSE.
module MixEntry {
  import MixLib.* from "./mixed_import_lib"
  var x: int
  observation bounded = and { x >= 0 }
  action init = all { x' = 0, h' = 0 }
  action step = any { init }
}
