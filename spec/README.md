# Verification-core specifications

Three Quint specifications for the quint-audit verification core, written
spec-first: the OCaml implementation reads these before writing code.
The product contract they implement is summarised in `../README.md`;
the per-spec statements below are the authority for each calculus.

- `qcalc.qnt` - the QP001 classification calculus. Models boolean
  property bodies as fixed-depth trees over literals, leaf variables,
  the connectives `and or not implies iff`, `eq`/`neq` over subtrees
  and a spine marker for unmodelled structure. The classifier is the
  truth-table calculus: it enumerates the assignments of the free
  leaves (every distinct variable, plus every `eq`/`neq` node whose
  subtrees are not canonically identical, as an opaque leaf) and
  returns `const-true`, `const-false`, `varies` or `unknown`. The
  downstream disposition passes only `varies`: a constant body is a QP001
  fail that exits 1, and an unclassifiable body is a QP001 coverage row
  (an `info` note that never affects the exit code). The two outcomes and
  their exit-code consequence are spec rows, not prose (`i_void_is_a_fail`,
  `i_refuse_unknown`). The property-subject
  admission is stated here: the gated qualifiers (plain `pure def`,
  `invariant` and `observation`) are admitted when the declaration is
  nullary, and the plain val forms (`val`, `pure val`, `temporal`) are
  admitted at any arity. The rule is a row, not a comment
  (`i_plain_val_forms_admitted`), and the composed seam with the decode
  contract's coverage exemption is pinned by
  `i_coverage_exemption_is_admission`.
- `rundisc.qnt` - the three-state run discipline. Models the
  observable facts of one quint invocation (exit-code class zero /
  nonzero / none, the run's own success and failure summaries, a
  timeout, the capture layer's empty report, the Quint 0.34.0
  observation outcome, and the 0.34 auto-checked-invariant failure
  fact) and the classifier that maps them to `passed` / `failed` /
  `did-not-run`, plus the verdict layer that only `failed` can reach
  and the QL004 witness-drive layer (version keying, the two output
  grammars, the count-to-finding rule). A pass requires a completed
  run: the observation verdict is keyed on the exit code - rc 0 is a
  completed no-violation run (reached, or the auto-checked warning
  line), `[not observed]` at rc nonzero is the QL004 red carried as a
  failed run (a finding, never a run error), and a killed run (rc
  none) is never a pass. An auto-checked-invariant failure is its own
  shape: it is never the `init returns false` reading, and the
  violated-invariant fact is owned by the driven checks (QL010).
- `irdecode.qnt` - the typed-IR decode contract. Models the
  source map as spans that name their source (main or imported), the
  per-source module extent, the declaration kinds and qualifiers
  0.33.1 and 0.34.0 emit, the reporting-set/census split and the
  coverage-row rule for a qualifier no check knows; plus the two
  report-health properties (the report decision never counts a state that
  binds no real value - `null`, `{}` and an action marker are not evidence -
  and refused states are disclosed). The contract is written against real
  decode
  shapes: imported spans and module extents, the nameless
  `import`/`instance` declarations, `assume`, the non-ASCII
  precondition and the 0.34 `invariant`/`observation` qualifiers.

## Not modelled

- Parsing and the typed IR. The tree shape is fixed-depth; the
  implementation reads bodies from quint's parse output. The
  `actionAll`/`actionAny` to `and`/`or` mapping happens before the
  calculus and is an implementation-side preprocessing step.
- Unbounded trees, name resolution and operators beyond the contract
  list. The spine marker stands for every unmodelled spine, and an
  operator outside the recognition set is a refusal, never a pass.
- `quint verify` beyond the recorded depth-2 cells, Apalache and temporal
  properties. The recorded instruments are bounded simulation plus
  run-level tests, with the depth-2 verify cells as a bounded
  cross-check, not a proof method.
- Fuzzing beyond the fixed domains. The qcalc invariants are quantified
  over a fixed 18-body pool; the rundisc invariants over the full
  288-combination cross product of observable facts (3 rc x 16
  summary/timeout/empty x 3 observation outcomes x 2 auto-check facts;
  the implementation's mirror domain stays at 96 facts until the
  mirror widens - see the obligations section). The invariants are
  domain-quantified, so every state of every bounded trace checks the
  entire domain - and the result is still recorded as bounded.

## Declaration disposition map

The decode contract's coverage rule and the QP001 admission rule compose over
every declaration the decoder can produce. This map states each cell's
disposition once, so a fix lands against the table rather than one
neighbouring cell at a time. The authority is four standing rules: the
coverage contract as written, the admission rule (`AnyArityQuals`), the
maintainer's unknown-kind contract and strict coverage for uncheckable
declarations. The owning checks are the ones the implementation's subject
filters name.

Arity is the `nullary` fact (no parameter is read by the body), not the
presence of a parameter list: a `pure def` whose parameters are unused is
nullary for every rule here.

The reading of "parameterised" is reads-a-parameter, and it is the
classification rule this spec and the implementation share (the shared
reading). It is not derived from quint's QNT200: the typechecker
rejects any parameterised `invariant` or `observation`, so at that level the
reads-a-parameter distinction is unobservable, and QNT200 is recorded here as
an upstream fact only. A later simplification of these rules to any-parameter
would be a semantic change and requires a contract change; it is not an
editorial cleanup.

| cell | disposition | pinned by |
|---|---|---|
| `def` / `val`, `pure val`, `temporal` - nullary or parameterised | checked: QP001 at any arity, plus QL006 for `val` and `pure val`; no coverage row | `i_plain_val_forms_admitted`, `i_coverage_exemption_is_admission`, `r_parameterised_val_draws_no_coverage` |
| `def` / `pure def` - nullary, or parameterised with no parameter read | checked: QP001 + QL006 + QP002; no coverage row | `i_admission_requires_nullary`, `r_invariant_is_property_subject` family |
| `def` / `invariant` - nullary | checked: QP001 + QL006, and the census/`--invariant` role; no coverage row | `i_new_kinds_are_subjects`, `r_invariant_qualifier_in_census` |
| `def` / `observation` - nullary | checked: QP001 + QL006, and the QL004 witness role; no coverage row | `i_new_kinds_are_subjects`, `r_observation_qualifier_is_subject` |
| `def` / `pure def` with a referenced parameter | coverage row, no property-check owner: it is a function, QP001 is inapplicable, the mode question is owned by QP002 | `i_gated_parameterised_requires_coverage`, `r_parameterised_puredef_requires_coverage` |
| `def` / `invariant` or `observation` - parameterised | coverage row, no property-check owner: the classification rule is reads-a-parameter, so the nullary-only property check does not apply; the typechecker's QNT200 rejection of the shape is an upstream fact, not this row's basis; QL006 keeps firing on it | `i_gated_parameterised_requires_coverage`, `r_parameterised_invariant_requires_coverage`, `r_parameterised_observation_requires_coverage` |
| `def` / `action` - nullary or parameterised | coverage row with no property-check owner: the shape checks (QL001, QL008, QL009) ask the action-shape question, not the property question, so they do not own the class; the row is a horizon-registry debt entry | `i_unowned_qualifier_requires_coverage`, `r_action_qualifier_requires_coverage`, `r_action_parameterised_requires_coverage`, `docs/coverage-horizons.jdn` |
| `def` / `run` - any arity | coverage row with no owner; the row is a horizon-registry debt entry and may only be retired when an owning check exists and the horizon is discharged | `i_unowned_qualifier_requires_coverage`, `r_run_qualifier_requires_coverage`, `docs/coverage-horizons.jdn` |
| `def` / plain `def` - any arity | coverage row with no owner; same horizon mechanics as `run` | `i_unowned_qualifier_requires_coverage`, `r_plain_def_qualifier_requires_coverage`, `docs/coverage-horizons.jdn` |
| `def` / no qualifier | coverage row | `i_every_uncheckable_decl_requires_coverage`, `r_unqualified_def_requires_coverage` |
| `def` / unknown qualifier | coverage row, never a pass | `i_unchecked_qualifier_requires_coverage`, `r_unknown_qualifier_requires_coverage` |
| `const`, `var`, `typedef`, `import`, `instance`, `assume` | coverage row | `i_every_uncheckable_decl_requires_coverage`, `r_const_kind_requires_coverage` |
| never-seen kind, with or without a property qualifier | coverage row; the kind outranks the qualifier | `i_unknown_kind_non_subject`, `i_coverage_only_for_unknown`, `r_future_kind_with_qualifier_requires_coverage` |

The property-level reading settles every cell above, and the same level
applies where the seam was left open. One rule governs the seams, stated
once: **an exemption from coverage requires a named check that interrogates
the class for the property question; a check that asks a different question
is not an owner.** A mode check (QP002), a non-triviality check
(QL006) and the action-shape checks (QL001, QL008, QL009) do not discharge a
property-coverage row, and no check may claim ownership of a class it does not
interrogate for the property question. The action qualifier is therefore a
debt row like `run` and a plain `def`, not a grandfathered exemption.

The three rows with no owner are the machine-checked debt entries, not prose
about a future check: `docs/coverage-horizons.jdn` records each class, its
owner (nil) and its horizon condition, and the horizon lint
(`quint-audit-horizons`) fails while an owner-nil row survives undischarged.
The lint also verifies every owner claim: the code must name a
registered check, the check must own the row's class for the property question,
and a discharge must carry the discharging check and date in the row itself.

## Bounded verification record

quint 0.33.1 and 0.34.0, simulator backend (`quint run`) and Apalache
(0.62.4, via `quint verify`, bounded). Every "no violation found" below
means no counterexample was observed in the runs executed; none of it is
a proof. `quint verify` is reported at its stated step bound. Bounds
everywhere: `--max-steps=30 --max-samples=100` for run cells;
`--max-steps=2` for the verify cells. The base-spec commands below were
run under both versions with identical verdicts.

The three specs are restructured to lint clean under quint-audit itself -
every symbolic string the contracts compare or return is a named
constant (the QL002 rule, followed by construction), the no-op stutter
branches are out of `step`, the thin delegating actions (setBody,
setFacts, setTick) are inlined into their runs, and `irdecode.qnt`'s flat
i_contract was grouped into two vals, each carrying the tick walk
as an antecedent (true in every reachable state) so the state dependency
is explicit and the free-leaf count is inside the truth table's bound.
Verification covers typecheck, the run tables above, the depth-2 verify
cells (including qcalc's eleven and rundisc's fifteen invariants, recorded
below), all sixteen mutant kills under both instruments and the
instrument check - all green, under both pinned quint versions. The
lints over all three specs return rc 0 with no fail or warn row; the
coverage rows the contract discloses (parameter-reading `pure def`s, `run`
declarations, plain `def`s and actions) are `info` and never affect the exit
code.

Base specs, all green:

| command | rc | result |
|---|---|---|
| `quint typecheck spec/qcalc.qnt` | 0 | clean |
| `quint typecheck spec/rundisc.qnt` | 0 | clean |
| `quint test spec/qcalc.qnt --match='^r_'` | 0 | 25 passing |
| `quint test spec/rundisc.qnt --match='^r_'` | 0 | 37 passing |
| `quint typecheck spec/irdecode.qnt` | 0 | clean |
| `quint test spec/irdecode.qnt --match='^r_'` | 0 | 30 passing |
| `quint verify spec/irdecode.qnt --invariant=i_contract --max-steps=2` | 0 | `[ok] No violation found` (Apalache 0.62.4) |
| `quint verify spec/qcalc.qnt --invariants i_exhaustive i_sound_true i_sound_false i_refuse_unknown i_eq_identity i_new_kinds_are_subjects i_no_non_property_subject i_admission_requires_nullary i_plain_val_forms_admitted i_coverage_exemption_is_admission i_void_is_a_fail --max-steps=2` | 0 | `[ok] No violation found` (Apalache 0.62.4) |
| `quint verify spec/rundisc.qnt --invariants i_total i_passed_requires_proof i_failed_requires_proof i_no_verdict i_timeout i_init_pass_requires_rust i_ts_pass_not_evidence i_init_error_both i_unpinned_not_evidence i_warning_no_violation_passes i_observation_rc_keyed i_observation_verdict_rc_keyed i_autoinv_never_init_false i_drive_keyed_on_version i_ql004_red_is_a_finding --max-steps=2` | 0 | `[ok] No violation found` (Apalache 0.62.4) |

Stated counts are assertions, not prose. `r_fact_universe_size` pins the
288-cell fact domain, `r_fact_universe_rows_complete` pins every
rc x observation row at 32 facts, `r_named_shapes_in_universe` pins every
named shape as a member of that domain, and `r_invariant_arms_reachable`
pins the contract invariants' central branches as inhabited.
`r_count_universe_size` pins the 32-cell count-evidence domain and
`r_ql004_red_arms_reachable` pins both pinned versions' QL004 red arms.
Each dimension of both encodings is decoded from its own index digit, so
the cross products the sections state are the cross products the sets
hold.

The adopted verify depth for `irdecode.qnt` is 2. Depths 2, 4 and 8 all
return `[ok] No violation found` with all 25 invariants holding, so 4 and
8 are decoration and the working depth is the shallowest stable one, 2.
Depth 2 is green on the grouped form, which carries the 25 component
invariants verbatim inside `i_source_map_contract` and
`i_decl_kind_report_contract`. The instrument is tested, not just green:
a planted `spanDecision` mutation (an imported span past its own source
decodes) is killed at depth 2 by `i_no_silent_wrong_span` and under
`quint run` by the restated `i_main_range_is_own_range`; a planted
report-decision mutation (junk counted as evidence) is killed under
`quint run` by `i_pass_requires_real_binding` and `i_no_pass_on_junk`.

Invariants, each verified with
`quint run spec/<spec>.qnt --invariant=<name> --max-steps=30 --max-samples=100`
(every one rc 0, `[ok] No violation found`):

| spec | invariant | statement |
|---|---|---|
| qcalc | `i_exhaustive` | a modelled-spine body is never `unknown` |
| qcalc | `i_sound_true` | `const-true` is true under every assignment |
| qcalc | `i_sound_false` | `const-false` is false under every assignment |
| qcalc | `i_refuse_unknown` | an unclassifiable body is a coverage row: `info` severity, never a fail and never a pass, and by itself never affects the exit code |
| qcalc | `i_void_is_a_fail` | a constant body is a fail and by itself sends the audit to exit 1 - never an exit-0 coverage row |
| qcalc | `i_eq_identity` | `eq(P,P)` is `const-true`; `eq(P,Q)` distinct is `varies` |
| qcalc | `i_new_kinds_are_subjects` | a nullary `invariant` or `observation` is a QP001 subject |
| qcalc | `i_no_non_property_subject` | an action, run or plain def is never a QP001 subject |
| qcalc | `i_admission_requires_nullary` | an admitted pure def, invariant or observation is nullary |
| qcalc | `i_plain_val_forms_admitted` | every plain val form - nullary or parameterised - is an admitted QP001 subject |
| qcalc | `i_coverage_exemption_is_admission` | the coverage exemption's class is inside the QP001 admission class, so an unadmitted val form can never be exempted from a coverage row |
| rundisc | `i_total` | every observable combination hits exactly one state |
| rundisc | `i_passed_requires_proof` | `passed` needs a completed run - an observation outcome at rc 0 with no failure summary, or rc 0 and the success summary; rc 0 with empty output is never `passed`, and rc none (a killed run) is never `passed` |
| rundisc | `i_failed_requires_proof` | `failed` needs rc != 0 and failure evidence: the failure summary, an observation outcome (the `[not observed]` red), or an auto-checked-invariant failure |
| rundisc | `i_observation_rc_keyed` | the 0.34 observation verdict is keyed on rc: rc 0 passes, rc nonzero is the QL004 red (failed, never a run error), rc none is never a pass |
| rundisc | `i_warning_no_violation_passes` | the 0.34 auto-checked observation warning line (rc 0) is a no-violation pass, kept distinct from the unreached shape at rc nonzero |
| rundisc | `i_observation_verdict_rc_keyed` | on a completed run, an observation outcome carries the lint verdict exactly when rc is nonzero |
| rundisc | `i_autoinv_never_init_false` | a 0.34 auto-check failure is never the `init returns false` shape; the violated-invariant fact is owned by the driven checks (QL010) |
| rundisc | `i_drive_keyed_on_version` | the QL004 drive and its output grammar are keyed on the observed version under the at-least reading: the observation drive exactly when the parsed (major, minor) pair is at least (0, 34), so 0.34.1 and 0.35.0 take it too; an unknown version takes the 0.33 witness drive |
| rundisc | `i_ql004_red_is_a_finding` | a zero or not-reached count on a witness candidate is the QL004 red - exit 1, never exit 2; a completed drive never exits 2 whatever the version, so an unparseable version string by itself never produces exit 2 |
| rundisc | `i_no_verdict` | only `failed` carries a lint verdict |
| rundisc | `i_timeout` | a timeout is `did-not-run`, never `failed` |
| rundisc | `i_init_pass_requires_rust` | an init pass is Rust evidence only |
| rundisc | `i_ts_pass_not_evidence` | the TypeScript `[ok]` shape cannot carry an init pass |
| rundisc | `i_init_error_both` | an init error is evidence on both backends |
| rundisc | `i_unpinned_not_evidence` | an unpinned backend produces no evidence |

## Quint 0.34.0 support window

Quint 0.34.0 (2026-11-22) adds two definition qualifiers, `invariant` and
`observation`, an `--observation` run flag, big integers beyond 64 bits and
a set of evaluator equality fixes. The audit supports both 0.33.1 and
0.34.0:

- The CI pin stays on 0.33.1 for this release; the toolchain test matrix
  runs the audit under both versions from the local installs. 0.33.1
  support ends when the CI pin moves to 0.34.0 or later - a named
  trigger, never silence: until that commit both output shapes are
  parsed and both drives are live. 0.34.0 support ends the same way, by
  a recorded pin move.
- The decode contract admits the `invariant` and `observation` qualifiers
  as first-class property subjects (irdecode and qcalc above). Coverage
  rows follow the coverage contract as written: a never-seen kind, a known non-subject
  kind and an unqualified def each carry an explicit row, and a
  qualifier no check knows is a coverage row, never a silent skip.
- The run discipline reads both output shapes: the 0.33 `[ok] No violation
  found` and the 0.34 `[warning] No violation found, but no trace reached
  <name>` line, plus the `[observed]` / `[not observed]` observation
  outcome. The QL004 witness drive is keyed on the observed quint version:
  0.33 uses `--witnesses=<name>` and parses `was witnessed in`; 0.34.0 and
  later use the observation drive - `--observation=<name>` at verbosity 2
  and the `Observations:` block (`was observed in`) (the at-least reading,
  compared as a parsed (major, minor) pair: 0.34.1 and 0.35.0 take the
  observation drive; the mirrored test pins 1.0.0 there too). An
  absent or unparseable version string takes the 0.33 witness drive and by
  itself never sends the audit to exit 2. The version string is recorded,
  and the version choice is the only comparison the tool makes. The drive
  keying, the two grammars and the count-to-finding rule are spec rows in
  rundisc.qnt's drive section (`i_drive_keyed_on_version`,
  `i_ql004_red_is_a_finding`), not prose only.
- The init runs' discipline under 0.34: the audit drives them with
  `--no-invariant`, so QL007 can only fire on a genuine init failure,
  and an auto-checked invariant of the audited unit that fails at init is
  reported as its own fact under the driven checks (QL010) - never as a
  false `init returns false`.
- QL010's attribution is unconditional: on quint 0.34 and later the audit asks its own init run with
  the auto-check enabled, so a declared invariant that fails is a named
  QL010 failure on every spec - with or without a witness candidate, and
  with or without supplied `--invariant` names. One declaration carries
  one verdict row: the auto-check attribution never shares a report with
  the not-evaluated note for the same declarations, and a declaration
  reached by both the supplied-invariant drive and the auto-check keeps
  the drive's finding, which carries the counterexample state. The audited
  unit is the entry module plus its imports, so an auto-checked invariant
  the module under audit does not declare is attributed to the unit and
  names its declaring module. An audited unit that declares no nullary
  invariant - locally or through its imports - reports the absence of the
  question (the not-evaluated note is legitimate only there); when the
  only nullary invariants are imported and the auto-check evaluated and
  passed them, the row is a pass naming the evaluated invariants. Under
  0.33 nothing auto-checks, so the note stays the accurate reading of an
  undeclared run. Pinned by the suite cells "the 0.34 auto-check
  attribution is unconditional", "one declaration, one QL010 row",
  "an imported invariant failure names its declaring module", "an
  imported-only passing invariant is a named pass" and "the note
  survives a unit with no invariant at all".
- Fixture provenance is per fixture, not per repository: the 0.33.1
  fixtures stay recorded from 0.33.1, and the new-definition fixtures
  carry their 0.34.0 parse in `test/fixtures/README.md`.

## Pinned implementation obligations (the mirror)

The 0.34 amendment touched the spec set only; the set is final. The
deltas the
amended rows pin, and the rows that pin them:

| obligation | spec rows |
|---|---|
| the init run drives `--no-invariant` under 0.34 | `i_autoinv_never_init_false` (rundisc) |
| the run-discipline facts gain the 0.34 auto-check failure (`autoInvFail`); the `Invariant violated` line is failure evidence; the verdict is attributed to the driven checks (QL010) | `i_autoinv_never_init_false`, `i_failed_requires_proof` (rundisc) |
| the observation verdict is rc-keyed: rc 0 passes; `[not observed]` at rc nonzero is the QL004 red (failed); a killed run carrying an observation line is did-not-run | `i_observation_rc_keyed`, `i_observation_verdict_rc_keyed`, `i_passed_requires_proof` (rundisc) |
| the coverage contract widens as written: rows for the known non-subject kinds (`const`, `var`, `typedef`, `import`, `instance`, `assume`) and an unqualified `def`; the never-seen kind and the unknown qualifier already carry rows, and the gated and unowned rows are pinned here | `i_every_uncheckable_decl_requires_coverage`, `i_gated_parameterised_requires_coverage`, `i_unowned_qualifier_requires_coverage`, `i_unknown_kind_non_subject` (irdecode) |
| the QL004 drive rows: version keying and the two grammars (implemented and mirrored), the count-to-finding red (exit 1, never exit 2) | `i_drive_keyed_on_version`, `i_ql004_red_is_a_finding` (rundisc) |

The QP001 fail-versus-coverage split adds no obligation: the
implementation already emits `Fail` for a constant body and `Info` for a
refusal (`lib/checks.ml`), and `Report.exit_code` counts only a `Fail`.
The amended qcalc rows (`i_void_is_a_fail`, `i_refuse_unknown`) pin that
behaviour, and the `sync` group's new cell mirrors it.

The coverage amendment closed the gated and unowned coverage rows
in the implementation: `lib/checks.ml` excludes a parameter-reading
`pure def`, `invariant` and `observation` from QP001 (the same
`NullaryRequired` rule qcalc states) and emits an `info` coverage row with
`owner = null` for each, and for `run` and a plain `def`. The horizon lint
(`quint-audit-horizons`, `docs/coverage-horizons.jdn`) fails while an
owner-nil row survives undischarged. The rows still owed are the known
non-subject kinds and the unqualified `def`.

Until the mirror widens, the suite's
`rundisc i_observation_rc_keyed` and
`rundisc i_observation_verdict_rc_keyed` cells mirror the rc-zero arms
only, and the fact-mirror domain stays at 96 combinations (spec domain
288). The rc-nonzero and rc-none arms and the `autoInvFail` fact are
the obligations above.

## Mutant table

Each mutant is a fixture cut from its spec with one planted mutation. The
rundisc m-a/m-b/m-c cuts predate the init-evidence layer; the qcalc cuts
were re-cut from the amended base, and the irdecode m-a cut from the
gated, action and unowned-row base, so every listed invariant is the amended
or restated row. A kill requires
both instruments: a violation of the named invariant under `quint run`
(bounded, trace saved) and a failure of the spec's own runs under `quint
test`. One instrument alone is not a kill. All sixteen kills are rc 1 on
both instruments, under both quint versions.

Kill commands, both rc 1 for every row:

```
quint run spec/mutants/<mutant>.qnt --invariant=<invariant> --max-steps=30 --max-samples=100
quint test spec/mutants/<mutant>.qnt --match='^r_'
```

| mutant | planted mutation | invariant violated | run(s) killed | trace |
|---|---|---|---|---|
| `mutants/qcalc-m-a.qnt` | `implies` dropped from the recognition set: a tautology over `implies` becomes `unknown` | `i_exhaustive` | `r_implies_tautology` | `mutants/traces/qcalc-m-a-i_exhaustive-{033,034}.txt` |
| `mutants/qcalc-m-b.qnt` | `unknown` mapped to the pass lane | `i_refuse_unknown` | `r_spine_refused` | `mutants/traces/qcalc-m-b-i_refuse_unknown-{033,034}.txt` |
| `mutants/qcalc-m-c.qnt` | the fail row's exit consequence is dropped (`exitOf` is constant 0): a void property reports as a fail that never sets exit 1 | `i_void_is_a_fail` | `r_void_true_is_a_fail`, `r_void_false_is_a_fail` | `mutants/traces/qcalc-m-c-i_void_is_a_fail-{033,034}.txt` |
| `mutants/qcalc-m-d.qnt` | a constant body is reported as an exit-0 coverage row instead of a fail (the first direction) | `i_void_is_a_fail` | `r_void_true_is_a_fail`, `r_void_false_is_a_fail` | `mutants/traces/qcalc-m-d-i_void_is_a_fail-{033,034}.txt` |
| `mutants/qcalc-m-e.qnt` | an unclassifiable body is reported as a fail instead of a coverage row (the second direction) | `i_refuse_unknown` | `r_spine_refused` | `mutants/traces/qcalc-m-e-i_refuse_unknown-{033,034}.txt` |
| `mutants/qcalc-m-f.qnt` | body-level `eq` identity rule dropped: `eq` is always a free leaf | `i_eq_identity` | `r_eq_identity`, `r_eq_node_identity` | `mutants/traces/qcalc-m-f-i_eq_identity-{033,034}.txt` |
| `mutants/qcalc-m-g.qnt` | the plain val forms are gated by arity: a parameterised `val`, `pure val` or `temporal` is denied QP001 admission (the defect class: the declaration loses its only check and the coverage exemption hides it) | `i_plain_val_forms_admitted`, `i_coverage_exemption_is_admission` | `r_parameterised_val_is_property_subject`, `r_parameterised_pureval_is_property_subject`, `r_parameterised_temporal_is_property_subject` | `mutants/traces/qcalc-m-g-i_plain_val_forms_admitted-{033,034}.txt`, `-i_coverage_exemption_is_admission-{033,034}.txt` |
| `mutants/rundisc-m-a.qnt` | rc 0 alone is sufficient for `passed` | `i_passed_requires_proof` | `r_masked_crash_did_not_run`, `r_zero_no_summary_did_not_run` | `mutants/traces/rundisc-m-a-i_passed_requires_proof-{033,034}.txt` |
| `mutants/rundisc-m-b.qnt` | a timeout classifies as `failed` | `i_timeout` | `r_timeout_did_not_run`, `r_timeout_no_verdict` | `mutants/traces/rundisc-m-b-i_timeout-{033,034}.txt` |
| `mutants/rundisc-m-c.qnt` | `did-not-run` produces a verdict | `i_no_verdict` | `r_masked_crash_no_verdict`, `r_timeout_no_verdict` | `mutants/traces/rundisc-m-c-i_no_verdict-{033,034}.txt` |
| `mutants/rundisc-m-d.qnt` | the backend gate is dropped: a TypeScript `[ok]` shape is accepted as an init pass | `i_init_pass_requires_rust`, `i_ts_pass_not_evidence` | `r_init_ts_pass_not_evidence`, `r_init_unpinned_not_evidence` | `mutants/traces/rundisc-m-d-i_init_pass_requires_rust-{033,034}.txt` |
| `mutants/irdecode-m-a.qnt` | `coverageRequired` drops its disjunction down to "a qualified def": the non-subject kinds, the unqualified def and the unknown kinds lose their coverage rows, and every qualified def falsely draws one - the checked property forms and the disclosed cells (the instrument) | `i_coverage_only_for_unknown`, `i_property_qualifier_is_checked` | `r_unqualified_def_requires_coverage`, `r_parameterised_val_draws_no_coverage`, `r_const_kind_requires_coverage`, `r_future_kind_requires_coverage`, `r_future_kind_with_qualifier_requires_coverage` | `mutants/traces/irdecode-m-a-i_coverage_only_for_unknown-{033,034}.txt`, `-i_property_qualifier_is_checked-{033,034}.txt` |
| `mutants/irdecode-m-e.qnt` | `coverageRequired` drops the gated and unowned disjuncts: a parameter-reading `pure def`, `invariant` and `observation`, and every non-property qualifier (an action, a `run`, a plain `def`) lose their coverage rows (the gap: no mutant killed either coverage rule) | `i_gated_parameterised_requires_coverage`, `i_unowned_qualifier_requires_coverage` | `r_parameterised_puredef_requires_coverage`, `r_parameterised_invariant_requires_coverage`, `r_parameterised_observation_requires_coverage`, `r_run_qualifier_requires_coverage`, `r_plain_def_qualifier_requires_coverage`, `r_action_qualifier_requires_coverage`, `r_action_parameterised_requires_coverage` | `mutants/traces/irdecode-m-e-i_gated_parameterised_requires_coverage-{033,034}.txt`, `-i_unowned_qualifier_requires_coverage-{033,034}.txt` |
| `mutants/irdecode-m-b.qnt` | the report decision counts a junk value as evidence: a state binding only `null`/`{}` reports as a pass (junk-valued evidence) | `i_pass_requires_real_binding`, `i_no_pass_on_junk` | `r_junk_only_state_refused` | `mutants/traces/irdecode-m-b-i_pass_requires_real_binding-{033,034}.txt`, `-i_no_pass_on_junk-{033,034}.txt` |
| `mutants/irdecode-m-c.qnt` | the report decision counts the action marker as a binding: a marker-only state reports as a pass (marker evidence) | `i_marker_is_not_a_binding`, `i_pass_requires_real_binding` | `r_marker_only_state_refused` | `mutants/traces/irdecode-m-c-i_marker_is_not_a_binding-{033,034}.txt`, `-i_pass_requires_real_binding-{033,034}.txt` |
| `mutants/irdecode-m-d.qnt` | `spanDecision` consults the main file's range: an imported span past its own source decodes when it fits the main file (the silent-wrong-span defect) | `i_main_range_is_own_range`, `i_no_silent_wrong_span` | `r_silent_wrong_span_refused` | `mutants/traces/irdecode-m-d-i_main_range_is_own_range-{033,034}.txt`, `-i_no_silent_wrong_span-{033,034}.txt` |

Per-mutant run outputs: `mutants/traces/<mutant>-runs-<ver>.txt`. Each trace
file carries the counterexample state, the simulator seed for reproduction
and `error: Invariant violated`.

Every surviving mutant check passed in the expected direction too: on
the base specs all runs named above are green, so each red is the
mutation, not a fixture bug.

## Mirrored tests

These specifications implement no OCaml. The property tests that mirror
them are pinned in the shapes here:

- The QP001 check (the truth-table check over the decoded IR) carries
  property tests asserting the qcalc invariants against the OCaml
  classifier, plus fixtures shaped like the qcalc runs: the
  `implies(x,x)` tautology, `or(x, not(x))`, `and(x, not(x))`,
  `iff(x, not(x))`, `eq(P,P)`, `eq(P,Q)` over distinct subtrees and
  the spine refusal. The disposition split adds one cell: a constant
  body's row is a fail and an unclassifiable body's row is an `info`
  coverage row, so the exit-code consequence is mirrored as well
  (`qcalc i_void_is_a_fail`). The 0.34 property-subject admission adds cells
  over the qualifier x arity domain: a nullary `invariant` and a nullary
  `observation` are admitted, a parameterised one is not, an action is never
  admitted, and a parameterised plain `val` and `temporal` are admitted at any
  arity (`test_qp001_parameterised_subjects`, the
  `qcalc i_plain_val_forms_admitted` cell). The composed cell
  (`qcalc i_coverage_exemption_is_admission`) pins the other half: the
  parameterised `val` and `temporal` in its fixture draw no coverage row,
  so the exemption is exercised only on a declaration QP001 checks. The
  The coverage amendment adds two cells over the `gated_param_probe` fixture: a
  parameterised `pure def`, `invariant` and `observation` draw no QP001 row
  and one `info` coverage row each with no owner
  (`irdecode i_gated_parameterised_requires_coverage`), and a `run`, a plain
  `def` and an action draw rows with no owner
  (`irdecode i_unowned_qualifier_requires_coverage`).
- The three-state classifier (in the run-driving checks)
  carries property tests asserting the five rundisc invariants over the
  observable-fact cross product, plus fixtures shaped like the rundisc
  runs: the masked-crash shape (rc 0 with empty output) first, then
  rc 0 without a summary, rc != 0 without a summary, the timeout and
  the missing binary. The 0.34 observation outcome adds three cells: a
  reached observation passes, the auto-checked warning line passes, and
  the unreached driven observation is the QL004 red (a failed run
  carrying the finding, never a run error - the rc-keyed verdict of the
  rule; the classifier-mirror cells carry the rc-zero arms
  until the mirror widens, per the obligations section). The
  backend-provenance layer adds the `initVerdict` mirror over the
  3 x 144 domain, the four named init runs and the backend-gate mutant
  as the regression fixture.
- The decode contract's report-health rows are mirrored in the pipeline
  group: a junk-valued state (`x: null`, `vars: {"x": {}}`) and a
  marker-only state each produce the did-not-run diagnostic, never a
  report row, and a refused state is disclosed (the restated
  `i_pass_requires_real_binding`, `i_no_pass_on_junk`,
  `i_marker_is_not_a_binding`, `i_refused_disclosed`).
- The coverage-horizon registry has its own group: the live registry fails
  on exactly the unowned classes (the debt clock - `run`, plain `def` and `action`), a row removed while its class is
  unowned fails, and an incoherent row (a discharge without an owner, or an
  undischarged owner-nil row) fails. The owner-verification assertions have four cells: an
  invented owner code fails, a real-but-wrong check (QL001 on `run`) fails, an
  evidence-free discharge fails, and a correctly-evidenced retired row passes.
  The horizon lint binary is the same check run from CI.
- The mutants double as regression fixtures: each planted mutation is
  a defect class the mirrored tests must catch on the implementation
  side.

## Maintainer notes (quint 0.33.1)

Facts that shaped these specs and will shape their maintenance:

- No recursive definitions (QNT099): use `fold`. No set `flatMap` or
  `toList`. No string concatenation: leaf identity is structural (a
  tagged record with `==`), which is also why the eq-leaf names cannot
  collide.
- `if (c) a else b` with the parentheses and without `then`; `not(x)`
  parenthesised; set membership is `.in(s)` or `.exists(e => e == x)`.
- `--match` on `quint test` is an unanchored regex: anchor it (`'^r_'`)
  or it also selects declarations whose names merely contain the
  pattern. A bare `quint test` selects zero runs and exits 0.
- `.then` chains require a matching effect signature across the
  composed actions; assertion runs therefore end in `.expect(...)`.
- `quint run` without `--seed` samples up to 10000 traces by default;
  domain-quantified invariants are heavy per state, so the record pins
  `--max-samples=100`.
- `--seed` changes the sample default to 1, not just the trace choice:
  a seeded run without an explicit `--max-samples` explores one trace.
  Any seeded cell passes both flags (quint 0.33.1, `cli.ts:450-453`).
- `quint run --verbosity=0` prints nothing on a clean run (verified:
  rc 0, zero bytes); the `[ok]` summary appears at level 1.
  The three-state classifier needs that summary, so classification is done at
  level 1 and level 0 is reserved for the false-init discriminator:
  a false init prints `error: Invariant violated` there, while levels
  1 and 2 crash while printing the counterexample.
