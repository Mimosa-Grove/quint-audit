// crossfile_position_lib - the cross-file library half: an unbounded law whose
// quantifier position matches the entry declaration position.
// Licence: AGPLv3 - see ../../LICENSE.
module CrossLib {
  val badLaw = and { Nat.forall(n => n >= 0) }
}
