// interior_line_tie - the span-interior tie at the drive layer: the supplied
// val composes a multi-line law whose sibling shares the law end line, and the
// row survives.
// Licence: AGPLv3 - see ../../LICENSE.
module InteriorLineTie {
  var x: int
  val supplied = and { law, tiny }
  val law = and { x >= 0,
    Nat.forall(n => n >= 0) } val tiny = and { x > 0 }
  action init = all { x' = 0 }
  action step = any { init }
}
