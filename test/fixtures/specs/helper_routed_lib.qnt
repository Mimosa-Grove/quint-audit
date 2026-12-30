// helper_routed_lib - the provenance half: the supplied invariant composes an
// unbounded law declared in its own module.
// Licence: AGPLv3 - see ../../LICENSE.
module HelperRoutedLib {
  var h: int
  val lawBody = and { Nat.forall(n => h + n >= h) }
  val supplied = and { lawBody }
}
