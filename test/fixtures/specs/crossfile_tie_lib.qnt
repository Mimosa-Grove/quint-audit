// crossfile_tie_lib - the cross-file library half: an unbounded observation
// whose refusal line matches the entry declarations line.
// Licence: AGPLv3 - see ../../LICENSE.
module CollisionLib {
  var y: int

  observation badObs = and { Nat.forall(n => y + n >= y) }
}
