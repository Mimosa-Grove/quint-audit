// init_bounded_neighbour - the init tie with an unbounded observation and a
// bounded neighbour: the tie counts unit observation spans only.
// Licence: AGPLv3 - see ../../LICENSE.
module InitBoundedNeighbour {
  var x: int
  observation slow = and { Nat.forall(n => x + n >= x) }
  observation quick = and { x >= 0 }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
