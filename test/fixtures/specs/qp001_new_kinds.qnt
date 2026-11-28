// qp001_new_kinds - the 0.34 property subjects: a nullary `invariant` and a
// nullary `observation` are QP001 subjects like a nullary `val`. Quint
// 0.34.0 parse. Licence: AGPLv3 - see ../../LICENSE.
module QP001NewKinds {
  var x: int

  action init = all { x' = 0 }
  action step = any { all { x' = x + 1 } }

  invariant voidInvariant = false
  observation voidObservation = false
  val voidVal = false
}
