// threehop_entry - the entry imports the declaring module only.
// Licence: AGPLv3 - see ../../LICENSE.
module ThreeHopEntry {
  import ThreeHopTop.* from "./threehop_top"
  var x: int
  action init = all { x' = 0 }
  action step = any { init }
}
