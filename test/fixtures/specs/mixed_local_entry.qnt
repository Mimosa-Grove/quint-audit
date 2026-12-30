// mixed_local_entry - the mixed-layer entry with the unbounded observation
// declared locally: it takes its named row, and the imported bounded sibling
// takes none.
// Licence: AGPLv3 - see ../../LICENSE.
module Mix2Entry {
  import Mix2Lib.* from "./mixed_local_lib"
  var x: int
  observation unbEntry = and { Nat.forall(n => x + n >= x) }
  action init = all { x' = 0, h' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
