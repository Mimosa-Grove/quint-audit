// mixed_local_lib - the mixed-layer library: a bounded observation beside an
// entry that declares an unbounded one.
// Licence: AGPLv3 - see ../../LICENSE.
module Mix2Lib {
  var h: int
  observation bLib = and { h >= 0 }
}
