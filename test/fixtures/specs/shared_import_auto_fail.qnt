// shared_import_auto_fail - the 0.34 auto-check shape of shared_import_fail:
// two audited modules import the same library declaration and each drives its
// own `init`, so quint auto-checks the same false invariant in both units and
// the two violations are identical in source, span and message. Both units'
// QL010 rows are `fail`; the flat findings list keeps one row. Runs under quint
// 0.34 only (the auto-check does not exist on 0.33.1). Licence: AGPLv3 - see
// ../../LICENSE.
module SharedImportAutoFailLib {
  var z: int

  invariant bad = z == 1
}

module SharedImportAutoFailA {
  import SharedImportAutoFailLib.*

  var a: int

  action init = all { a' = 0, z' = 0 }
  action step = any { init }
}

module SharedImportAutoFailB {
  import SharedImportAutoFailLib.*

  var b: int

  action init = all { b' = 0, z' = 0 }
  action step = any { init }
}
