// shared_import_fail - two audited modules import the same library and each
// imports the same failing declaration, so each unit drives the identical
// failure through the same imported name. The report-wide dedup collapses the
// identical rows in the flat findings list; each module's own verdict is still
// the failure its unit observed, so both QL010 rows are `fail`. Nullary `val`
// keeps the cell runnable under both quint pins. Licence: AGPLv3 - see
// ../../LICENSE.
module SharedImportFailLib {
  var z: int

  action init = all { z' = 0 }
  action step = any { init }

  val bad = z == 1
}

module SharedImportFailA {
  import SharedImportFailLib.*
}

module SharedImportFailB {
  import SharedImportFailLib.*
}
