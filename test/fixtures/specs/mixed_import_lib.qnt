// mixed_import_lib - the mixed-layer library: an unbounded observation
// imported into an entry that declares a bounded one.
// Licence: AGPLv3 - see ../../LICENSE.
module MixLib {
  var h: int
  observation unb = and { Nat.forall(n => h + n >= h) }
}
