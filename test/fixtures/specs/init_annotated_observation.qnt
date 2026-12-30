// init_annotated_observation - the init-layer tie with a type-annotated
// observation: the annotation does not move the span, so the init skip row
// lands.
// Licence: AGPLv3 - see ../../LICENSE.
module InitObsAnnotated {
  var x: int
  observation typed: bool = and { Nat.forall(n => x + n >= x) }
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
