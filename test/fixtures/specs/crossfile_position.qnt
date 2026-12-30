// crossfile_position - the cross-file position check: the lib unbounded law
// refuses the supplied drive, and its quantifier line and column coincide with
// the entry supplied val span.
// Licence: AGPLv3 - see ../../LICENSE.
module CrossEntry {
  val supplied = and { law2, badLaw, x >= 0, x < 100, x > -1, x <= 99 }
  var x: int
  val law2 = and { 1 >= 0 }
  import CrossLib.* from "./crossfile_position_lib"
  action init = all { x' = 0 }
  action step = any { init }
}
