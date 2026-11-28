// supplied_entry_val_init - a nullary `val init` in the entry module itself.
// The module is then not hostable: an `init` that is not an action gives the
// drive no run to start, and quint refuses the name (QNT501, measured on
// both pins). No module in the file has an `init` action, so the supplied
// name is the contracted usage error naming the module that cannot host the
// run and the reason - before the fix the audit read the val as hostable,
// attempted the drive, and reported a QL007 row against the val
// declaration. Licence: AGPLv3 - see ../../LICENSE.
module SuppliedEntryValInit {
  var x: int

  val init = true

  val safety = x > 0

  action step = all { x' = x }
}
