// init_imported_multiline - the init-layer tie for an imported multi-line
// observation: the refusal cites the library quantifier line, and the init
// skip row lands.
// Licence: AGPLv3 - see ../../LICENSE.
module ImportedObsLib {
  var libPad: int
  observation slow = and {
    Nat.forall(n => libPad + n >= libPad)
  }
}

module ImportedObsEntry {
  import ImportedObsLib.*
  var x: int
  action init = all { x' = 0 }
  action advance = all { x' = x + 1 }
  action step = any { advance }
}
