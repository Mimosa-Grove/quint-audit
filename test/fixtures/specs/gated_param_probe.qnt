// gated_param_probe - the coverage-row fixture: every disposition the
// coverage contract discloses or checks, in one module. Quint 0.34.0 parse
// (the parameterised gated shapes are QNT200-rejected upstream and exist
// only in parse IR; the fixture records the parse, not a typecheck).
// Licence: AGPLv3 - see ../../LICENSE.
module GatedParamProbe {
  var x: int

  action init = all { x' = 0 }
  action step = any { all { x' = x + 1 } }

  // the gated property qualifiers, parameterised with a referenced parameter:
  // coverage rows, not QP001 subjects
  pure def gatedPureDef(p: int): bool = p > x
  invariant gatedInvariant(p: int): bool = p > x
  observation gatedObservation(p: int): bool = p > x

  // the gated shape with an unused parameter is nullary for every rule: a
  // checked subject, no coverage row
  pure def unusedParamPureDef(p: int): bool = x >= 0

  // the unowned non-property qualifiers: coverage rows (horizon debt)
  run s_runnull = init.then(step)
  def s_plainnull = 1
  action s_actionnull = all { x' = x }

  // checked subjects: no coverage row
  invariant checkedInvariant = x >= 0
  observation checkedObservation = x >= 0
  val checkedVal = x >= 0
  pure def checkedPureDef = x >= 0
  val parameterisedVal(p: int): bool = p > x
  temporal checkedTemporal = always(x >= 0)
}
