// quantifier_multiline - the multiline-quantifier shape: the quantifier
// interior spans several lines.
// Licence: AGPLv3 - see ../../LICENSE.
module QuantMultiline {
  var x: int
  val law = Nat.forall(n =>
    and {
      x + n >= x,
      n >= 0
    })
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
