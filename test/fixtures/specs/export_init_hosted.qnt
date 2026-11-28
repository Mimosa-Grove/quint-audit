// export_init_hosted - the entry declares no `init`; the init and the
// supplied name both arrive through a re-export in the intermediate module.
// The unit is hostable, so the supplied name is evaluated and named, never
// skipped with the no-name note. Licence: AGPLv3 - see ../../LICENSE.
module ExportInitLib {
  var a: int

  action init = all { a' = 0 }
  action step = any { init }

  val cap = a >= 0
}

module ExportInitMid {
  import ExportInitLib.*
  export ExportInitLib.*

  var c: int
}

module ExportInitEntry {
  import ExportInitMid.*
}
