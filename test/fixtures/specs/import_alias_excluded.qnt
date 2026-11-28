// import_alias_excluded - an aliased import and an aliased instance import
// reach their declarations only through the alias prefix, so a supplied name
// they declare is outside the audited unit and the resolution refuses it.
// Licence: AGPLv3 - see ../../LICENSE.
module ImportAliasLib {
  var a: int

  val shared = a >= 0
}

module ImportQualInstanceLib {
  const c: int
  var b: int

  val priced = b >= 0
}

module ImportAliasEntry {
  import ImportAliasLib as Alias

  var x: int

  action init = all { x' = 0 }
  action step = any { init }
}

module ImportQualInstanceEntry {
  import ImportQualInstanceLib(c = 1) as Priced

  var y: int

  action init = all { y' = 0 }
  action step = any { init }
}
