// supplied_sibling_nowhere - the boundary: the supplied name resolves in NO
// module of the file, so the contracted usage error stands (exit 2),
// reachable only from the program-wide resolution - never from a sibling that
// merely lacks the name. Licence: AGPLv3 - see
// ../../LICENSE.
module SuppliedSiblingNowhereA {
  var x: int

  action init = all { x' = 0 }
  action step = any { init }
}

module SuppliedSiblingNowhereB {
  var y: int

  action init = all { y' = 1 }
  action step = any { init }
}
