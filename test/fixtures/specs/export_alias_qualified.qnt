// export_alias_qualified - an export written against a qualified alias
// (`import Lib as Q  export Q.*`). quint resolves the aliased module's names
// at the entry, so the aliased module joins the audited unit and the supplied
// name is evaluated and named. Licence: AGPLv3 - see ../../LICENSE.
module ExportAliasLib {
  var a: int

  action init = all { a' = 0 }
  action step = any { init }

  val cap = a >= 0
}

module ExportAliasMid {
  import ExportAliasLib as Q
  export Q.*
}

module ExportAliasEntry {
  import ExportAliasMid.*
}
