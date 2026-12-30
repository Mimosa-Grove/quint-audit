// sameline_order_observation - the line-sharing tie with the unbounded
// observation first: the bounded sibling still takes no skip row.
// Licence: AGPLv3 - see ../../LICENSE.
module SameLineOrder {
  var x: int
  observation unbounded = and { Nat.forall(n => x + n >= x) } observation bounded = and { x >= 0 }
  action init = all { x' = 0 }
  action step = any { init }
}
