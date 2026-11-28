// qcalc.qnt - the QP001 classification calculus for the quint-audit
// verification core: the truth-table calculus that decides whether a
// boolean property body is a constant. The contract is stated in
// ./README.md. AGPLv3 - see ../LICENSE.
// MUTANT qcalc-m-g: the plain val forms are narrowed to NullaryRequired - a
// parameterised val, pure val or temporal is denied QP001 admission. The rule
// row (i_plain_val_forms_admitted), the composed coverage-seam row
// (i_coverage_exemption_is_admission) and the three parameterised-subject
// runs die.
module qcalc {

  // A boolean body is a fixed-depth tree: a Body node applies an operator
  // to two Node1s; a Node1 applies an operator to two atoms; "wrap" lifts a
  // single atom to a node (its right child is an ignored dummy literal).
  // The spec is about the classification function's contract, not parsing.
  type Atom = { kind: str, lit: bool, name: str }
  type Node1 = { op: str, l: Atom, r: Atom }
  type Body = { op: str, l: Node1, r: Node1 }

  // The enum vocabulary: every symbolic string the contract compares or
  // returns is a named constant (the QL002 rule, followed by construction -
  // no comparison reads a raw literal). The only raw strings left are leaf
  // data: variable names and LeafKey tags, which are never compared.
  pure def K_LIT: str = "lit"
  pure def K_VAR: str = "var"
  pure def K_SPINE: str = "spine"

  pure def OP_WRAP: str = "wrap"
  pure def OP_AND: str = "and"
  pure def OP_OR: str = "or"
  pure def OP_NOT: str = "not"
  pure def OP_IMPLIES: str = "implies"
  pure def OP_IFF: str = "iff"
  pure def OP_EQ: str = "eq"
  pure def OP_NEQ: str = "neq"

  pure def CLASS_CONST_TRUE: str = "const-true"
  pure def CLASS_CONST_FALSE: str = "const-false"
  pure def CLASS_VARIES: str = "varies"
  pure def CLASS_UNKNOWN: str = "unknown"

  pure def DECISION_PASS: str = "pass"

  // The two non-pass dispositions, kept distinct because they carry different
  // consequences: a constant body is a QP001 fail (the audit exits 1 on it);
  // a body the calculus cannot classify is a QP001 coverage row, an `info`
  // note that never affects the exit code.
  pure def DECISION_FAIL: str = "fail"
  pure def DECISION_COVERAGE: str = "coverage"

  // ---- the QP001 property-subject admission ----------------------------
  //
  // A declaration is a QP001 subject when its qualifier names a property and
  // the declaration is nullary (a parameterised one is a function, not a
  // property). Quint 0.34.0 added two property qualifiers, `invariant` and
  // `observation`; both are state predicates and are admitted exactly like a
  // plain `val`. This section is the contract for that admission.
  pure def QUAL_VAL: str = "val"
  pure def QUAL_PUREVAL: str = "pureval"
  pure def QUAL_PUREDEF: str = "puredef"
  pure def QUAL_TEMPORAL: str = "temporal"
  pure def QUAL_INVARIANT: str = "invariant"
  pure def QUAL_OBSERVATION: str = "observation"
  pure def QUAL_ACTION: str = "action"
  pure def QUAL_RUN: str = "run"
  pure def QUAL_PLAIN: str = "def"

  pure def PropertyQuals: Set[str] =
    Set(QUAL_VAL, QUAL_PUREVAL, QUAL_PUREDEF, QUAL_TEMPORAL,
        QUAL_INVARIANT, QUAL_OBSERVATION)

  pure def NewQuals: Set[str] = Set(QUAL_INVARIANT, QUAL_OBSERVATION)

  // These qualifiers are admitted only when nullary: the check reads a
  // property body, and a parameter makes the declaration a function. The plain
  // val forms are the QP001 subjects whatever their arity (the
  // implementation's property set predates the parameter rule);
  // `AnyArityQuals` names that class so the rule has a row, not only a
  // comment.
  pure def NullaryRequired: Set[str] =
    Set(QUAL_PUREDEF, QUAL_INVARIANT, QUAL_OBSERVATION, QUAL_VAL,
        QUAL_PUREVAL, QUAL_TEMPORAL)

  pure def AnyArityQuals: Set[str] = Set(QUAL_VAL, QUAL_PUREVAL, QUAL_TEMPORAL)

  // nullary: no parameter is read by the body (the implementation's
  // `parameter_referenced` guard). A declaration that reads a parameter is a
  // function, not a property.
  type SubjectCase = { qualifier: str, nullary: bool }

  pure def subjectCase(k: int): SubjectCase = {
    qualifier:
      if (k / 2 == 0) QUAL_VAL
      else if (k / 2 == 1) QUAL_PUREVAL
      else if (k / 2 == 2) QUAL_PUREDEF
      else if (k / 2 == 3) QUAL_TEMPORAL
      else if (k / 2 == 4) QUAL_INVARIANT
      else if (k / 2 == 5) QUAL_OBSERVATION
      else if (k / 2 == 6) QUAL_ACTION
      else QUAL_RUN,
    nullary: (k % 2) == 0
  }

  pure def SubjectUniverse: Set[SubjectCase] = 0.to(15).map(k => subjectCase(k))

  pure def propertyQualifier(q: str): bool = q.in(PropertyQuals)

  pure def admittedAsProperty(k: SubjectCase): bool =
    propertyQualifier(k.qualifier)
    and (if (k.qualifier.in(NullaryRequired)) k.nullary else true)

  // The composed shape with irdecode's coverage exemption. A def carrying a
  // known property qualifier is exempt from irdecode's coverage row on the
  // premise that a check applies to it (spec/irdecode.qnt
  // `i_property_qualifier_is_checked`). For the plain val forms that check is
  // QP001 and nothing else, so the exemption is sound only while they are
  // admitted at any arity: a denied admission would leave the declaration
  // neither checked nor covered - the silent class the coverage contract forbids. This set is
  // the exemption class as it concerns this calculus; the gated qualifiers are
  // owned by their own checks and are outside the row's scope.
  pure def coverageExempt(k: SubjectCase): bool =
    propertyQualifier(k.qualifier) and k.qualifier.in(AnyArityQuals)

  // atoms: "lit" carries its value in lit; "var" is a leaf named name;
  // "spine" marks an unmodelled expression spine - the refusal marker.
  pure def LIT(v: bool): Atom = { kind: K_LIT, lit: v, name: "" }
  pure def VAR(n: str): Atom = { kind: K_VAR, lit: false, name: n }
  pure def SPINE: Atom = { kind: K_SPINE, lit: false, name: "" }

  pure def w1(a: Atom): Node1 = { op: OP_WRAP, l: a, r: LIT(false) }
  pure def n1(op: str, l: Atom, r: Atom): Node1 = { op: op, l: l, r: r }
  pure def n2(op: str, l: Node1, r: Node1): Body = { op: op, l: l, r: r }

  // the connective semantics, uniform over both node levels
  pure def applyOp(op: str, l: bool, r: bool): bool =
    if (op == OP_WRAP) l
    else if (op == OP_AND) l and r
    else if (op == OP_OR) l or r
    else if (op == OP_NOT) not(l)
    else if (op == OP_IMPLIES) l implies r
    else if (op == OP_IFF) l iff r
    else if (op == OP_EQ) l == r
    else if (op == OP_NEQ) l != r
    else false

  // The contract's modelled operator list (QP001).
  // Fixed: the invariants are stated against this set and no mutant edits it.
  pure def ContractOps: Set[str] = Set(OP_AND, OP_OR, OP_NOT, OP_IMPLIES, OP_IFF, OP_EQ, OP_NEQ, OP_WRAP)

  // The classifier's recognition set. Equal to the contract list; the
  // spec-level mutants edit this def (mutant m-a drops OP_IMPLIES).
  pure def RecognisedOps: Set[str] = Set(OP_AND, OP_OR, OP_NOT, OP_IMPLIES, OP_IFF, OP_EQ, OP_NEQ, OP_WRAP)

  // refusal: a spine atom anywhere, or an operator outside the recognition
  // set, makes the body unclassifiable
  pure def atomSpine(a: Atom): bool = a.kind == K_SPINE

  pure def n1Spine(n: Node1): bool = atomSpine(n.l) or atomSpine(n.r)

  pure def bodySpine(b: Body): bool = n1Spine(b.l) or n1Spine(b.r)

  pure def n1Refuses(n: Node1): bool =
    (not(n.op.in(RecognisedOps))) or atomSpine(n.l) or atomSpine(n.r)

  pure def bodyRefuses(b: Body): bool =
    (not(b.op.in(RecognisedOps))) or n1Refuses(b.l) or n1Refuses(b.r)

  // contract-side modelled-spine check, the antecedent of I-EXHAUSTIVE and
  // I-EQ-IDENTITY: built only from ContractOps and the spine markers, never
  // from the classifier's recognition set
  pure def n1Modelled(n: Node1): bool =
    n.op.in(ContractOps) and not(atomSpine(n.l)) and not(atomSpine(n.r))

  pure def spineModelled(b: Body): bool =
    b.op.in(ContractOps) and n1Modelled(b.l) and n1Modelled(b.r)

  // Free leaves of the truth table: every distinct var atom, plus
  // every eq/neq node whose subtrees are not canonically identical, as an
  // opaque leaf. Leaf identity is structural: two occurrences of the same
  // subtree share one leaf (they carry the same value); distinct subtrees
  // get distinct leaves. eq/neq with identical subtrees contributes its
  // constant (true/false), not a leaf.
  type LeafKey = { tag: str, name: str, sub1: Node1, sub2: Body }

  // dummy fillers so every LeafKey has the full record shape
  pure def DUMMY1: Node1 = { op: OP_WRAP, l: LIT(false), r: LIT(false) }
  pure def DUMMY2: Body = { op: OP_WRAP, l: DUMMY1, r: DUMMY1 }

  pure def keyVar(n: str): LeafKey = { tag: "v", name: n, sub1: DUMMY1, sub2: DUMMY2 }
  pure def keyEqN1(n: Node1): LeafKey = { tag: "e1", name: "", sub1: n, sub2: DUMMY2 }
  pure def keyEqB(b: Body): LeafKey = { tag: "e2", name: "", sub1: DUMMY1, sub2: b }

  pure def leafAtom(a: Atom): Set[LeafKey] =
    if (a.kind == K_VAR) Set(keyVar(a.name)) else Set()

  pure def leavesN1(n: Node1): Set[LeafKey] =
    if (n.op == OP_WRAP) leafAtom(n.l)
    else if (n.op == OP_EQ or n.op == OP_NEQ)
      (if (n.l == n.r) Set() else Set(keyEqN1(n)))
    else leafAtom(n.l).union(leafAtom(n.r))

  pure def leavesBody(b: Body): Set[LeafKey] =
    if (b.op == OP_WRAP) leavesN1(b.l)
    else if (b.op == OP_EQ or b.op == OP_NEQ)
      (if (b.l == b.r) Set() else Set(keyEqB(b)))
    else leavesN1(b.l).union(leavesN1(b.r))

  // concrete evaluation: the definitional ground truth. An assignment is the
  // set of free leaves assigned true; eq/neq compares the concrete values
  // of its two subtrees.
  pure def evalAtom(a: Atom, asg: Set[LeafKey]): bool =
    if (a.kind == K_LIT) a.lit
    else if (a.kind == K_VAR) keyVar(a.name).in(asg)
    else false

  pure def evalN1(n: Node1, asg: Set[LeafKey]): bool =
    applyOp(n.op, evalAtom(n.l, asg), evalAtom(n.r, asg))

  pure def evalBody(b: Body, asg: Set[LeafKey]): bool =
    applyOp(b.op, evalN1(b.l, asg), evalN1(b.r, asg))

  // every var leaf appearing anywhere in the body (concrete eval reads
  // them, including inside eq children)
  pure def varKeysAtom(a: Atom): Set[LeafKey] =
    if (a.kind == K_VAR) Set(keyVar(a.name)) else Set()

  pure def varKeysN1(n: Node1): Set[LeafKey] =
    varKeysAtom(n.l).union(varKeysAtom(n.r))

  pure def varKeysBody(b: Body): Set[LeafKey] =
    varKeysN1(b.l).union(varKeysN1(b.r))

  // table evaluation: how the classifier values a body while enumerating
  // assignments over its free leaves. A var atom reads its leaf; an eq/neq
  // with identical subtrees contributes its constant; an eq/neq with
  // distinct subtrees reads its opaque free leaf.
  pure def tabAtom(a: Atom, asg: Set[LeafKey]): bool =
    if (a.kind == K_LIT) a.lit
    else if (a.kind == K_VAR) keyVar(a.name).in(asg)
    else false

  pure def tabN1(n: Node1, asg: Set[LeafKey]): bool =
    if (n.op == OP_EQ or n.op == OP_NEQ)
      (if (n.l == n.r) (n.op == OP_EQ) else keyEqN1(n).in(asg))
    else applyOp(n.op, tabAtom(n.l, asg), tabAtom(n.r, asg))

  pure def tabBody(b: Body, asg: Set[LeafKey]): bool =
    if (b.op == OP_EQ or b.op == OP_NEQ)
      (if (b.l == b.r) (b.op == OP_EQ) else keyEqB(b).in(asg))
    else applyOp(b.op, tabN1(b.l, asg), tabN1(b.r, asg))

  // assignment enumeration over the free leaves (all subsets), built by
  // fold: 0.33 forbids recursive defs (QNT099) and has no set flatMap
  pure def extendSubsets(acc: Set[Set[LeafKey]], e: LeafKey): Set[Set[LeafKey]] =
    acc.union(acc.map(t => t.union(Set(e))))

  pure def allSubsets(s: Set[LeafKey]): Set[Set[LeafKey]] =
    s.fold(Set(Set()), (acc, e) => extendSubsets(acc, e))

  // the classifier (QP001's truth table): unknown on refusal; otherwise
  // evaluate the table over every assignment of the free leaves
  pure def classify(b: Body): str =
    if (bodyRefuses(b)) CLASS_UNKNOWN
    else {
      val rs = allSubsets(leavesBody(b)).map(a => tabBody(b, a))
      if (rs.forall(x => x)) CLASS_CONST_TRUE
      else if (rs.forall(x => not(x))) CLASS_CONST_FALSE
      else CLASS_VARIES
    }

  // downstream decision: only a varying body passes. A constant body is a
  // QP001 fail; an unclassifiable body is a QP001 coverage row - never a pass
  // and never a fail (the fail-versus-coverage split of QP001
  // row, ../README.md). `exitOf` states each disposition's exit-code
  // consequence: a fail exits 1, and neither a pass nor a coverage row does.
  pure def disposition(b: Body): str =
    if (classify(b) == CLASS_VARIES) DECISION_PASS
    else if (classify(b) == CLASS_UNKNOWN) DECISION_COVERAGE
    else DECISION_FAIL

  pure def exitOf(d: str): int =
    if (d == DECISION_FAIL) 1 else 0

  // the bounded verification domain: a representative pool of bodies
  // covering every contract shape (tautologies, contradictions, varying
  // bodies, eq identities and non-identities, spines, wraps)
  pure def NOT1(a: Atom): Node1 = n1(OP_NOT, a, LIT(false))

  pure def b_implies_taut: Body = n2(OP_IMPLIES, w1(VAR("x")), w1(VAR("x")))
  pure def b_and_not: Body = n2(OP_AND, w1(VAR("x")), NOT1(VAR("x")))
  pure def b_or_not: Body = n2(OP_OR, w1(VAR("x")), NOT1(VAR("x")))
  pure def b_or_true: Body = n2(OP_OR, w1(LIT(true)), w1(VAR("x")))
  pure def b_and_false: Body = n2(OP_AND, w1(LIT(false)), w1(VAR("x")))
  pure def b_implies_lits: Body = n2(OP_IMPLIES, w1(LIT(true)), w1(LIT(false)))
  pure def b_iff_not: Body = n2(OP_IFF, w1(VAR("x")), NOT1(VAR("x")))
  pure def b_or_xy: Body = n2(OP_OR, w1(VAR("x")), w1(VAR("y")))
  pure def b_and_xy: Body = n2(OP_AND, w1(VAR("x")), w1(VAR("y")))
  pure def b_eq_ident: Body = n2(OP_EQ, w1(VAR("x")), w1(VAR("x")))
  pure def b_eq_distinct: Body = n2(OP_EQ, w1(VAR("x")), w1(VAR("y")))
  pure def b_eq_nodes_ident: Body =
    n2(OP_EQ, n1(OP_OR, VAR("x"), VAR("y")), n1(OP_OR, VAR("x"), VAR("y")))
  pure def b_eq_nodes_distinct: Body =
    n2(OP_EQ, n1(OP_OR, VAR("x"), VAR("y")), n1(OP_AND, VAR("x"), VAR("y")))
  pure def b_neq_ident: Body = n2(OP_NEQ, w1(VAR("x")), w1(VAR("x")))
  pure def b_spine_and: Body = n2(OP_AND, w1(SPINE), w1(VAR("x")))
  pure def b_spine_eq: Body = n2(OP_EQ, w1(SPINE), w1(SPINE))
  pure def b_implies_nodes: Body =
    n2(OP_IMPLIES, n1(OP_OR, VAR("x"), VAR("y")), n1(OP_OR, VAR("x"), VAR("y")))
  pure def b_wrap_top: Body = n2(OP_WRAP, n1(OP_OR, VAR("x"), VAR("y")), w1(LIT(false)))

  pure def Pool: Set[Body] = Set(
    b_implies_taut,
    b_and_not,
    b_or_not,
    b_or_true,
    b_and_false,
    b_implies_lits,
    b_iff_not,
    b_or_xy,
    b_and_xy,
    b_eq_ident,
    b_eq_distinct,
    b_eq_nodes_ident,
    b_eq_nodes_distinct,
    b_neq_ident,
    b_spine_and,
    b_spine_eq,
    b_implies_nodes,
    b_wrap_top
  )

  // the state machine: walks pool bodies so `quint run` exercises the
  // classifier; the invariants below are pool-quantified and hold at
  // every state regardless of the walk
  var body: Body

  // A state-reading witness for QL004: the model state is inside its own
  // domain, true in every state, so the sampled witness count equals the
  // sampled trace count. The equality against `true` keeps the body a
  // proposition without making it a literal comparison.
  val witness_body_domain = body.in(Pool) == true

  action init = all {
    nondet b = Pool.oneOf()
    body' = b
  }

  action step = any {
    all {
      nondet b = Pool.oneOf()
      body' = b
    }
  }

  // the contract runs: each pins one classification fact the OCaml
  // implementation must mirror; the spec mutants die here (and under
  // `quint run --invariant`, never only one instrument)
  run r_implies_tautology = all { body' = b_implies_taut }.expect(classify(body) == CLASS_CONST_TRUE)
  run r_or_not_tautology = all { body' = b_or_not }.expect(classify(body) == CLASS_CONST_TRUE)
  run r_and_not_contradiction = all { body' = b_and_not }.expect(classify(body) == CLASS_CONST_FALSE)
  run r_iff_not_contradiction = all { body' = b_iff_not }.expect(classify(body) == CLASS_CONST_FALSE)
  run r_or_varies = all { body' = b_or_xy }.expect(classify(body) == CLASS_VARIES)
  run r_wrap_varies = all { body' = b_wrap_top }.expect(classify(body) == CLASS_VARIES)
  run r_eq_identity = all { body' = b_eq_ident }.expect(classify(body) == CLASS_CONST_TRUE)
  run r_eq_node_identity = all { body' = b_eq_nodes_ident }.expect(classify(body) == CLASS_CONST_TRUE)
  run r_eq_distinct_varies = all { body' = b_eq_distinct }.expect(classify(body) == CLASS_VARIES)
  run r_neq_identity_false = all { body' = b_neq_ident }.expect(classify(body) == CLASS_CONST_FALSE)
  run r_spine_unknown = all { body' = b_spine_and }.expect(classify(body) == CLASS_UNKNOWN)
  run r_spine_eq_unknown = all { body' = b_spine_eq }.expect(classify(body) == CLASS_UNKNOWN)
  run r_spine_refused = all { body' = b_spine_and }.expect(
    and { disposition(body) == DECISION_COVERAGE,
          exitOf(disposition(body)) == 0 })
  run r_sound_true_all_assignments = all { body' = b_or_not }.expect(
    allSubsets(varKeysBody(body)).forall(a => evalBody(body, a)))
  run r_sound_false_all_assignments = all { body' = b_and_not }.expect(
    allSubsets(varKeysBody(body)).forall(a => not(evalBody(body, a))))
  // the 0.34 property-subject admission
  run r_invariant_is_property_subject = all { body' = b_or_xy }.expect(
    admittedAsProperty({ qualifier: QUAL_INVARIANT, nullary: true }))
  run r_observation_is_property_subject = all { body' = b_or_xy }.expect(
    admittedAsProperty({ qualifier: QUAL_OBSERVATION, nullary: true }))
  run r_parameterised_observation_not_subject = all { body' = b_or_xy }.expect(
    not(admittedAsProperty({ qualifier: QUAL_OBSERVATION, nullary: false })))
  run r_action_not_property_subject = all { body' = b_or_xy }.expect(
    not(admittedAsProperty({ qualifier: QUAL_ACTION, nullary: true })))
  // the plain val forms are admitted at any arity - the rows `SubjectUniverse`
  // carries for them, and no cell read before the admission rule
  run r_parameterised_val_is_property_subject = all { body' = b_or_xy }.expect(
    admittedAsProperty({ qualifier: QUAL_VAL, nullary: false }))
  run r_parameterised_pureval_is_property_subject = all { body' = b_or_xy }.expect(
    admittedAsProperty({ qualifier: QUAL_PUREVAL, nullary: false }))
  run r_parameterised_temporal_is_property_subject = all { body' = b_or_xy }.expect(
    admittedAsProperty({ qualifier: QUAL_TEMPORAL, nullary: false }))
  // the QP001 fail-versus-coverage split: a void property is a fail (exit 1)
  // and a refusal is a coverage row (exit 0), never the other way round
  run r_void_true_is_a_fail = all { body' = b_or_true }.expect(
    and { disposition(body) == DECISION_FAIL, exitOf(disposition(body)) == 1 })
  run r_void_false_is_a_fail = all { body' = b_and_not }.expect(
    and { disposition(body) == DECISION_FAIL, exitOf(disposition(body)) == 1 })
  run r_varying_body_passes = all { body' = b_or_xy }.expect(
    and { disposition(body) == DECISION_PASS, exitOf(disposition(body)) == 0 })

  // the contract invariants (I-*), pool-quantified so every state of every
  // bounded run checks every pool body. Verified bounded via `quint run`;
  // recorded as bounded, never claimed as proofs.

  // I-EXHAUSTIVE: a body whose spine is modelled is classified a constant
  // or varies - never unknown
  val i_exhaustive = Pool.forall(b =>
    implies(spineModelled(b), classify(b).in(Set(CLASS_CONST_TRUE, CLASS_CONST_FALSE, CLASS_VARIES))))

  // I-SOUND-TRUE: const-true means true under every assignment (definition
  // soundness; the table's free leaves over-approximate the concrete ones)
  val i_sound_true = Pool.forall(b =>
    implies(classify(b) == CLASS_CONST_TRUE,
      allSubsets(varKeysBody(b)).forall(a => evalBody(b, a))))

  // I-SOUND-FALSE: const-false means false under every assignment
  val i_sound_false = Pool.forall(b =>
    implies(classify(b) == CLASS_CONST_FALSE,
      allSubsets(varKeysBody(b)).forall(a => not(evalBody(b, a)))))

  // I-VOID-IS-A-FAIL: a constant body (a void property) is a QP001 fail, and
  // by itself sends the audit to exit 1 - never an exit-0 coverage row
  val i_void_is_a_fail = Pool.forall(b =>
    implies(classify(b).in(Set(CLASS_CONST_TRUE, CLASS_CONST_FALSE)),
      and { disposition(b) == DECISION_FAIL, exitOf(disposition(b)) == 1 }))

  // I-REFUSE-UNKNOWN: an unclassifiable body is a QP001 coverage row - an
  // `info` note, never a fail and never a pass, and by itself never affects
  // the exit code (the other half of the void/fail-versus-coverage split)
  val i_refuse_unknown = Pool.forall(b =>
    implies(or(bodySpine(b), classify(b) == CLASS_UNKNOWN),
      and { disposition(b) == DECISION_COVERAGE,
            exitOf(disposition(b)) == 0 }))

  // I-EQ-IDENTITY: eq over canonically identical subtrees is const-true;
  // eq over distinct subtrees is varies
  val i_eq_identity = Pool.forall(b =>
    and {
      implies(
        and { b.op == OP_EQ, b.l == b.r, spineModelled(b) },
        classify(b) == CLASS_CONST_TRUE),
      implies(
        and { b.op == OP_EQ, b.l != b.r, spineModelled(b) },
        classify(b) == CLASS_VARIES)
    })

  // I-NEW-KINDS-ARE-SUBJECTS: a nullary `invariant` or `observation` is a
  // QP001 subject - the 0.34 kinds are admitted, never silently skipped
  val i_new_kinds_are_subjects = SubjectUniverse.forall(k =>
    implies(and { k.qualifier.in(NewQuals), k.nullary }, admittedAsProperty(k)))

  // I-NO-NON-PROPERTY-SUBJECT: an action, run or plain def is never a QP001
  // subject
  val i_no_non_property_subject = SubjectUniverse.forall(k =>
    implies(not(propertyQualifier(k.qualifier)), not(admittedAsProperty(k))))

  // I-ADMISSION-REQUIRES-NULLARY: an admitted pure def, invariant or
  // observation reads no parameter (its body is not a function over one)
  val i_admission_requires_nullary = SubjectUniverse.forall(k =>
    implies(and { admittedAsProperty(k), k.qualifier.in(NullaryRequired) },
            k.nullary))

  // I-PLAIN-VAL-FORMS-ADMITTED: every plain val form - nullary or
  // parameterised - is an admitted QP001 subject. A narrowing by arity would
  // drop a parameterised val from the audit, and composed with irdecode's
  // coverage exemption (I-COVERAGE-EXEMPTION-IS-ADMISSION) it would leave the
  // declaration neither checked nor covered.
  val i_plain_val_forms_admitted = SubjectUniverse.forall(k =>
    implies(k.qualifier.in(AnyArityQuals), admittedAsProperty(k)))

  // I-COVERAGE-EXEMPTION-IS-ADMISSION: the coverage exemption's class is
  // inside the QP001 admission class. Green by construction on the base spec
  // (the exemption is scoped to the arity-free qualifiers); its teeth are the
  // qcalc-m-g mutant, which gates the plain val forms by arity.
  val i_coverage_exemption_is_admission = SubjectUniverse.forall(k =>
    implies(coverageExempt(k), admittedAsProperty(k)))
}
