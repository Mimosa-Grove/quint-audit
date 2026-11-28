// ql006_param_inv - QL006 subjecthood of parameterised invariant/observation
// (spec/README.md disposition map: "QL006 keeps firing on it").
// Quint 0.34.0 parse; the parameterised property shapes are QNT200-rejected
// at typecheck and exist here in the parse IR only.
// Licence: AGPLv3 - see ../LICENSE.
module QL006ParamInv {
  var x: int

  action init = all { x' = 0 }
  action step = any { all { x' = x + 1 } }

  invariant inv(p: int): bool = p > x
  observation obs(p: int): bool = p > x
  invariant inv0 = x >= 0
}
