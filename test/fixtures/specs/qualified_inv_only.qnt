// qualified_inv_only - the entry module's only invariant declarations are
// reached through qualified imports (`import M`), which a quint drive for the
// entry module cannot check: the audited unit's invariant set (the entry
// module plus its unqualified imports) holds no evaluable declaration, so
// QL010 takes the not-evaluated note. Under quint 0.34 and later the
// declaration kind exists; the 0.33 pins refuse the file at parse.
// Licence: AGPLv3 - see ../../LICENSE.
module QualifiedInvLibA {
  var a: int

  invariant dup = a >= 0
}

module QualifiedInvLibB {
  var b: int

  invariant dup = b >= 0
}

module QualifiedInvOnly {
  import QualifiedInvLibA
  import QualifiedInvLibB

  var x: int

  action init = all { x' = 0 }
  action step = any { init }
}
