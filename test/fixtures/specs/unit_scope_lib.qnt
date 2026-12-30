// unit_scope_lib - the library: the unbounded law an unqualified import
// provides to the entry own supplied val.
// Licence: AGPLv3 - see ../../LICENSE.
module UnitScopeLib {
  var h: int
  val lawBody = and { Nat.forall(n => h + n >= h) }
}
