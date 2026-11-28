// unit_init_lib - declares the `init` action and the supplied invariant the
// entry drives through an unqualified import. Licence: AGPLv3 - see
// ../../LICENSE.
module UnitInitLib {
  var x: int

  action init = all { x' = 0 }
  action step = any { init }

  val safety = x > 0
}
