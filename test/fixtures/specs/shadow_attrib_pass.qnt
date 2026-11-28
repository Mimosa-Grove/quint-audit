// shadow_attrib_pass - the entry imports one library and passes its `dup`
// invariant; an unrelated module declares a same-named invariant. The pass row
// names the module the entry imports, never the unrelated one.
// Licence: AGPLv3 - see ../../LICENSE.
module ShadowAttribUsedLib {
  var y: int

  invariant dup = y >= 0
}

module ShadowAttribUnrelatedLib {
  var z: int

  invariant dup = z >= 0
}

module ShadowAttribPass {
  import ShadowAttribUsedLib.*

  var x: int

  action init = all { x' = 0, y' = 0 }
  action step = any { init }
}
