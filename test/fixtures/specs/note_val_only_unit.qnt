// note_val_only_unit - the audited unit declares two nullary vals and no
// `invariant` declaration, so the auto-check census is empty and QL010 takes
// the not-evaluated note. Both vals are evaluable when a supplied name asks
// for them, which is the separate reading the note does not describe. Runs
// under both quint pins. Licence: AGPLv3 - see ../../LICENSE.
module NoteValLibA {
  var a: int

  val va = a >= 0
}

module NoteValLibB {
  var b: int

  val vb = b >= 0
}

module NoteValOnly {
  import NoteValLibA.*
  import NoteValLibB.*

  action init = all { a' = 0, b' = 0 }
  action step = any { init }
}
