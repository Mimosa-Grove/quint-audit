// qualified_ref_lib - the library: the unbounded law reached through a
// qualified import reference.
// Licence: AGPLv3 - see ../../LICENSE.
module QualifiedLib {
  val lawBody = and { Nat.forall(n => n >= 0) }
}
