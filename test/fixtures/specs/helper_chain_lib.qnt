// helper_chain_lib - the helper-of-helper root: the supplied invariant
// composes a helper whose own body composes the unbounded law.
// Licence: AGPLv3 - see ../../LICENSE.
module HelperChainLib {
  var h: int
  val lawBody = and { Nat.forall(n => h + n >= h) }
  val helper = and { lawBody }
}
