// shadow_own_entry - the entry declares a bounded lawBody of the same name as
// the leaf unbounded law, and the imported declaration resolves through its
// own provenance.
// Licence: AGPLv3 - see ../../LICENSE.
module ShadowOwnEntry {
  import ShadowOwnMid.* from "./shadow_own_mid"
  var x: int
  val lawBody = and { x >= 0 }
  action init = all { x' = 0 }
  action step = any { init }
}
