// note_parseonly_sibling - an unimported sibling module declares a
// parameterised invariant, which quint's typecheck rejects. The declaration is
// outside the audited unit and stops the entry's init run anyway, so QL010
// takes the not-evaluated note with QL007 carrying the error. The declaration
// kind exists from quint 0.34, so the 0.33 pins refuse the file at parse.
// Licence: AGPLv3 - see ../../LICENSE.
module NoteParseonlySibling {
  var s: int

  invariant pi(v: int): bool = v >= 0
}

module NoteParseonlyEntry {
  var x: int

  invariant ok = x >= 0

  action init = all { x' = 0 }
  action step = any { init }
}
