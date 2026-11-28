// unit_shadow_local - the entry declares its own `init` and `safety`; the
// sibling's unit carries the same supplied name through its own unqualified
// import. The entry's local declaration stays the subject.
// Licence: AGPLv3 - see ../../LICENSE.
module UnitShadowLib {
  var y: int

  action init = all { y' = 0 }
  action step = any { init }

  val safety = y >= 0
}

module UnitShadowSibling {
  import UnitShadowLib.*

  var z: int
}

module UnitShadowEntry {
  var x: int

  action init = all { x' = 0 }
  action step = any { init }

  val safety = x > 0
}
