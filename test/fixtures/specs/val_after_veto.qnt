// val_after_veto - a witness val declared after the unbounded observation: its
// extent cannot reach the quantifier, so the drive keeps its failure and takes
// no skip row.
// Licence: AGPLv3 - see ../../LICENSE.
module ValAfterVeto {
  var x: int
  observation slow = and { Nat.forall(n => x + n >= x) }
  val pad = and { x >= 0, x >= 0, x >= 0, x >= 0 }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
