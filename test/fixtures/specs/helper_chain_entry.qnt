// helper_chain_entry - the entry whose supplied val composes the imported
// helper, which composes the unbounded law in its own module.
// Licence: AGPLv3 - see ../../LICENSE.
module HelperChainEntry {
  import HelperChainLib.* from "./helper_chain_lib"
  var x: int
  val supplied = and { x >= 0, helper }
  action init = all { x' = 0, h' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
