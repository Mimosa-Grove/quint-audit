// supplied_lib_val_init - the library module declares a nullary `val init`:
// a name quint's own drive refuses (QNT501). Hostability requires an `init`
// ACTION, so the library cannot host a supplied name and resolution skips
// it; the entry module evaluates the supplied name and reports its
// violation. Before the fix the library read as hostable on the name alone
// and the audit died with a usage error false for the entry that declares
// the name. The import is qualified: the wildcard form puts the val in the
// entry's own namespace, where quint refuses the whole file at parse
// (measured on both pins). Licence: AGPLv3 - see ../../LICENSE.
module SuppliedLibValInitLib {
  val init = true
}

module SuppliedLibValInit {
  import SuppliedLibValInitLib

  var x: int

  val safety = x > 0

  action init = all { x' = 0 }
  action step = any { init }
}
