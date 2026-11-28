// rundisc.qnt - the three-state run discipline for the quint-audit
// verification core: classifying a quint invocation as passed, failed or
// did-not-run from its observable facts, including the capture-layer
// masking shape (a crash inside a capture layer presents rc 0 AND empty
// output), the 0.34 observation verdict and the QL004 witness drive. The
// contract is stated in ./README.md. AGPLv3 - see ../LICENSE.
module rundisc {

  // The enum vocabulary: every symbolic string the contract compares or
  // returns is a named constant (the QL002 rule, followed by construction -
  // no comparison reads a raw literal).
  pure def RC_ZERO: str = "zero"
  pure def RC_NONZERO: str = "nonzero"
  pure def RC_NONE: str = "none"

  pure def S_PASSED: str = "passed"
  pure def S_FAILED: str = "failed"
  pure def S_DID_NOT_RUN: str = "did-not-run"
  pure def S_NOT_EVIDENCE: str = "not-evidence"

  pure def V_VERDICT: str = "verdict"
  pure def V_NONE: str = "none"

  // The observation outcome of a 0.34 run (Quint 0.34.0 added observation
  // definitions and `--observation`). The verdict the outcome carries is
  // keyed on the exit code (the 0.34 rule): rc 0 is a completed
  // no-violation run - `observed`, or the auto-checked-observation warning
  // line; rc nonzero is the QL004 red (`[not observed]`: the candidate was
  // never witnessed - a finding, not a run error); rc none is never a pass.
  pure def OBS_NONE: str = "none"
  pure def OBS_OBSERVED: str = "observed"
  pure def OBS_NOT_REACHED: str = "not-reached"

  pure def B_RUST: str = "rust"
  pure def B_TYPESCRIPT: str = "typescript"
  pure def B_UNPINNED: str = ""

  // The observable facts of one quint invocation, as the harness sees them
  // after any capture layer. rc: zero | nonzero | none (killed - no
  // exit code observable). successSummary/failureSummary: the run's own
  // summary lines present in the output. emptyOutput: the capture layer's
  // report was empty - the masked-crash presentation. observation: none |
  // observed | not-reached - the 0.34 observation outcome line, when one is
  // present. autoInvFail: a Quint 0.34 auto-checked main-module invariant
  // failed during the run (the `Invariant violated` line) - its own shape,
  // distinguishable in output; the violated-invariant fact is owned by the
  // audit's driven checks (QL010), never by the init classifier.
  type Facts = { rc: str, timedOut: bool, successSummary: bool, failureSummary: bool, emptyOutput: bool, observation: str, autoInvFail: bool }

  pure def Bools: Set[bool] = Set(true, false)

  // The bounded verification domain: the full cross product of observable
  // facts (3 rc values x 16 summary/timeout/empty combinations x 3
  // observation outcomes x 2 auto-check facts = 288), decoded from integers
  // because 0.33 sets have no flatMap. The four dimensions are independent
  // digits of the index: rc, the four summary/timeout/empty bits, the
  // observation outcome and the auto-check fact each read their own
  // modulus, so the encoding delivers the stated 288 cells and every
  // rc x observation row. The stated counts are assertions, not prose:
  // `r_fact_universe_size` and `r_fact_universe_rows_complete` pin them.
  pure def rcOf(i: int): str =
    if (i == 0) RC_ZERO else if (i == 1) RC_NONZERO else RC_NONE

  pure def obsOf(i: int): str =
    if (i == 0) OBS_NONE else if (i == 1) OBS_OBSERVED else OBS_NOT_REACHED

  pure def bit(k: int, w: int): bool = ((k / w) % 2) == 1

  pure def factOf(k: int): Facts = {
    rc: rcOf((k % 48) / 16),
    timedOut: bit(k, 1),
    successSummary: bit(k, 2),
    failureSummary: bit(k, 4),
    emptyOutput: bit(k, 8),
    observation: obsOf((k % 144) / 48),
    autoInvFail: k / 144 == 1
  }

  pure def FactUniverse: Set[Facts] = 0.to(287).map(k => factOf(k))

  // The number of universe facts in one rc x observation row (every row
  // holds 16 summary/timeout/empty combinations x 2 auto-check facts).
  pure def rowSize(r: str, o: str): int =
    FactUniverse.filter(f => and { f.rc == r, f.observation == o }).size()

  // named shapes used by the runs
  pure def f_clean_pass: Facts =
    { rc: RC_ZERO, timedOut: false, successSummary: true, failureSummary: false, emptyOutput: false, observation: OBS_NONE, autoInvFail: false }
  pure def f_clean_fail: Facts =
    { rc: RC_NONZERO, timedOut: false, successSummary: false, failureSummary: true, emptyOutput: false, observation: OBS_NONE, autoInvFail: false }
  // the masked-crash shape: rc 0 as the capture layer reports it, empty output
  pure def f_masked_crash: Facts =
    { rc: RC_ZERO, timedOut: false, successSummary: false, failureSummary: false, emptyOutput: true, observation: OBS_NONE, autoInvFail: false }
  pure def f_zero_no_summary: Facts =
    { rc: RC_ZERO, timedOut: false, successSummary: false, failureSummary: false, emptyOutput: false, observation: OBS_NONE, autoInvFail: false }
  pure def f_nonzero_no_summary: Facts =
    { rc: RC_NONZERO, timedOut: false, successSummary: false, failureSummary: false, emptyOutput: false, observation: OBS_NONE, autoInvFail: false }
  pure def f_timeout: Facts =
    { rc: RC_NONE, timedOut: true, successSummary: false, failureSummary: false, emptyOutput: false, observation: OBS_NONE, autoInvFail: false }
  pure def f_missing_binary: Facts =
    { rc: RC_NONE, timedOut: false, successSummary: false, failureSummary: false, emptyOutput: false, observation: OBS_NONE, autoInvFail: false }
  // The 0.34 shapes. The auto-checked-observation warning line is a
  // no-violation run (rc 0). A `--observation=<name>` run that never reaches
  // the observation exits nonzero with the not-reached outcome: that is the
  // QL004 red - the candidate was never witnessed - carried as a failed run,
  // never a run error. A reached observation exits zero with the observed
  // outcome. A killed run that printed an observation line has no exit code:
  // it never completed, and it is never a pass.
  pure def f_observation_warning: Facts =
    { rc: RC_ZERO, timedOut: false, successSummary: false, failureSummary: false, emptyOutput: false, observation: OBS_NOT_REACHED, autoInvFail: false }
  pure def f_observation_driven_unreached: Facts =
    { rc: RC_NONZERO, timedOut: false, successSummary: false, failureSummary: false, emptyOutput: false, observation: OBS_NOT_REACHED, autoInvFail: false }
  pure def f_observation_reached: Facts =
    { rc: RC_ZERO, timedOut: false, successSummary: false, failureSummary: false, emptyOutput: false, observation: OBS_OBSERVED, autoInvFail: false }
  pure def f_observation_killed: Facts =
    { rc: RC_NONE, timedOut: false, successSummary: false, failureSummary: false, emptyOutput: false, observation: OBS_OBSERVED, autoInvFail: false }
  // The 0.34 auto-check shape (the spec-fix probe capture): a main-module
  // invariant failed during the run - the `Invariant violated` line with no
  // run summary. The shape classifies failed (a real red carrying a
  // verdict); the verdict is attributed to the audit's driven checks
  // (QL010), never to QL007's init-returns-false reading.
  pure def f_autoinv_at_init: Facts =
    { rc: RC_NONZERO, timedOut: false, successSummary: false, failureSummary: false, emptyOutput: false, observation: OBS_NONE, autoInvFail: true }

  // Every named shape is a member of the universe (pinned by
  // `r_named_shapes_in_universe`): a shape outside it would let a run set
  // a fact state the universe-quantified invariants never see.
  pure def NamedShapes: Set[Facts] =
    Set(f_clean_pass, f_clean_fail, f_masked_crash, f_zero_no_summary,
        f_nonzero_no_summary, f_timeout, f_missing_binary,
        f_observation_warning, f_observation_driven_unreached,
        f_observation_reached, f_observation_killed, f_autoinv_at_init)

  // The classifier. `passed` requires a completed run: rc 0 with the run's
  // own success summary, or an observation outcome at rc 0 with no failure
  // summary (the 0.34 observation shapes). A killed run (rc none) never
  // completed, and is never a pass. `failed` requires rc nonzero and
  // failure evidence: the run's own failure summary, an observation outcome
  // (the `[not observed]` QL004 red), or an auto-checked-invariant failure
  // (the `Invariant violated` line). Everything else - the masked-crash
  // shape, a timeout, a kill with no observation line, and any run whose
  // own proof summary is missing - is `did-not-run`. Contradictory
  // observables (a summary claimed on empty output) are refused, never
  // passed.
  pure def classifyRun(f: Facts): str =
    if (f.timedOut) S_DID_NOT_RUN
    else if (f.emptyOutput) S_DID_NOT_RUN
    else if (f.rc == RC_NONE) S_DID_NOT_RUN
    else if (and { not(f.observation == OBS_NONE), not(f.failureSummary) })
      (if (f.rc == RC_ZERO) S_PASSED else S_FAILED)
    else if (and { f.rc == RC_ZERO, f.successSummary }) S_PASSED
    else if (and { f.rc == RC_NONZERO,
                   or(f.failureSummary, or(not(f.observation == OBS_NONE), f.autoInvFail)) })
      S_FAILED
    else S_DID_NOT_RUN

  // The verdict layer: only a failed run produces a lint verdict (only
  // `failed` can produce a lint finding); `did-not-run` is exit code 2 and
  // produces no verdict at all.
  pure def verdictOf(f: Facts): str =
    if (classifyRun(f) == S_FAILED) V_VERDICT else V_NONE

  // The init-returns-false shape (QL007's object): the init run's own
  // failure, reported by its own failure summary, with no auto-check
  // failure. Init's contract is "established a state", so QL007 can only
  // fire on a genuine init failure. A 0.34 auto-check failure is never this
  // shape: the invariant-violated-at-init fact is owned by the audit's
  // driven checks (QL010), and the pinned runner change drives init runs
  // with `--no-invariant` under 0.34, so the auto-check cannot fire in an
  // init run at all.
  pure def initReturnsFalse(f: Facts): bool =
    and { f.rc == RC_NONZERO, f.failureSummary, not(f.autoInvFail) }

  // The backend-provenance layer. The three-state
  // classifier is over one invocation's observable facts, but the same facts
  // mean different things per backend: a false `init` on TypeScript is
  // reported as [ok] with rc 0 and non-empty output - the exact shape
  // classified `passed`. An init PASS therefore requires Rust evidence. An
  // init ERROR is observable on both backends, so a TypeScript failure stays
  // evidence. An unpinned backend is never evidence. The contract, stated in
  // ./README.md: an init pass is Rust evidence only, an init error is evidence
  // on both backends, and an unpinned backend is never evidence.
  pure def BackendUniverse: Set[str] = Set(B_RUST, B_TYPESCRIPT, B_UNPINNED)

  pure def initVerdict(backend: str, f: Facts): str =
    if (backend == B_TYPESCRIPT and classifyRun(f) == S_PASSED) S_NOT_EVIDENCE
    else if (backend == B_RUST or backend == B_TYPESCRIPT) classifyRun(f)
    else S_NOT_EVIDENCE

  // ---- the QL004 witness drive: version keying and the two grammars ------
  // The drive is keyed on the observed quint version. Quint 0.33 drives
  // `--witnesses=<name>` and parses the witness-count line (`<name> was
  // witnessed in N trace(s) out of M explored (P%)`); Quint 0.34 and later drive
  // `--observation=<name>` at verbosity 2 and parse the `Observations:`
  // block (`<name> was observed in N trace(s) out of M explored (P%)`).
  // The key is the at-least reading, stated once (../README.md and
  // spec/README.md): every release at (0, 34) or after uses the observation
  // drive, judged on the parsed (major, minor) pair rather than a token
  // match, so 0.34.1, 0.35.0 and any later release take the observation
  // drive. An absent or unparseable version string is V_UNKNOWN: it takes
  // the 0.33 witness drive (the version comparison's default), and the
  // version string by itself never sends the audit to exit 2 - the exit
  // code is the drive outcome's alone. A zero or not-reached count on a
  // witness candidate is a QL004 finding (the check's red, exit 1), never
  // a run error (exit 2).

  // A parsed version as the comparison reads it: `quint --version` yields a
  // `major.minor.patch` string, and only the first two components key the
  // drive. An absent or unparseable string is the unparsed row.
  type Ver = { parsed: bool, major: int, minor: int }

  pure def V_033: str = "0.33.1"
  pure def V_034: str = "0.34.0"
  pure def V_LATER: str = "1.0.0"
  pure def V_UNKNOWN: str = "unknown"

  pure def VERB_WITNESSED: str = "was witnessed in"
  pure def VERB_OBSERVED: str = "was observed in"

  pure def D_WITNESS: str = "witness"
  pure def D_OBSERVATION: str = "observation"

  pure def v033: Ver = { parsed: true, major: 0, minor: 33 }
  pure def v034: Ver = { parsed: true, major: 0, minor: 34 }
  pure def v0341: Ver = { parsed: true, major: 0, minor: 34 }
  pure def v035: Ver = { parsed: true, major: 0, minor: 35 }
  pure def v1: Ver = { parsed: true, major: 1, minor: 0 }
  pure def vUnparsed: Ver = { parsed: false, major: 0, minor: 0 }

  // The version rows the keying is checked over: the 0.33 line, the 0.34
  // line (0.34.0 and 0.34.1 share the (0, 34) pair), 0.35.0 and 1.0.0 (the
  // two later releases a token match used to misclassify), and an unparsed
  // string.
  pure def VersionUniverse: Set[Ver] =
    Set(v033, v034, v0341, v035, v1, vUnparsed)

  // The at-least predicate the implementation compares with
  // (`version_at_least`, lib/run_checks.ml): (major, minor) at or after the
  // wanted pair. An unparsed string is never at least anything.
  pure def atLeast(v: Ver, wantedMajor: int, wantedMinor: int): bool =
    v.parsed
    and (v.major > wantedMajor
         or (and { v.major == wantedMajor, v.minor >= wantedMinor }))

  // The version class of a parsed version. V_033 names the 0.33 witness
  // band: every parsed release before 0.34 takes the 0.33 surface (0.33.1
  // is the only pre-0.34 release in the support window). V_034 is the 0.34
  // line, V_LATER every later release, and V_UNKNOWN is reserved for an
  // absent or unparseable string.
  pure def versionClass(v: Ver): str =
    if (not(v.parsed)) V_UNKNOWN
    else if (v.major == 0 and v.minor == 33) V_033
    else if (v.major == 0 and v.minor == 34) V_034
    else if (atLeast(v, 0, 34)) V_LATER
    else V_033

  pure def observationDrive(v: Ver): bool = atLeast(v, 0, 34)

  pure def driveOf(v: Ver): str =
    if (observationDrive(v)) D_OBSERVATION else D_WITNESS

  // The grammar each drive parses (the R5 captures and the 0.33 witness
  // captures): the witness drive reads the witness-count line; the
  // observation drive reads the `Observations:` block.
  pure def parsedVerb(v: Ver): str =
    if (observationDrive(v)) VERB_OBSERVED else VERB_WITNESSED

  // The drive selection and its grammar implement the at-least reading: the
  // observation drive exactly when the parsed pair is at least (0, 34); the
  // witness drive otherwise, including an unparsed string.
  val i_drive_keyed_on_version = VersionUniverse.forall(v =>
    and {
      implies(observationDrive(v),
              and { driveOf(v) == D_OBSERVATION, parsedVerb(v) == VERB_OBSERVED }),
      implies(not(observationDrive(v)),
              and { driveOf(v) == D_WITNESS, parsedVerb(v) == VERB_WITNESSED }),
      implies(not(v.parsed),
              and { driveOf(v) == D_WITNESS, parsedVerb(v) == VERB_WITNESSED })
    })

  // The count evidence of one witness drive, over the pinned version
  // classes: whether the driven run completed, whether the drive's grammar
  // produced a count line, and the count itself (0 = the candidate was
  // never witnessed). The four dimensions are four independent bits of the
  // index (version bits 0-1, completed bit 2, countLine bit 3, count bit
  // 4), so all 32 combinations exist - including a completed case for each
  // pinned version, which `r_count_universe_size` and
  // `r_ql004_red_arms_reachable` pin.
  type CountCase = { version: str, completed: bool, countLine: bool, count: int }

  pure def vClass(i: int): str =
    if (i == 0) V_033 else if (i == 1) V_034 else if (i == 2) V_LATER else V_UNKNOWN

  pure def countCase(k: int): CountCase = {
    version: vClass(k % 4),
    completed: bit(k, 4),
    countLine: bit(k, 8),
    count: if (bit(k, 16)) 1 else 0
  }

  pure def CountUniverse: Set[CountCase] = 0.to(31).map(k => countCase(k))

  pure def QL_GREEN: str = "green"
  pure def QL_RED: str = "red"
  pure def QL_NO_RUN: str = "did-not-run"

  // The QL004 outcome of one drive: a run that did not complete is not a
  // verdict at all; on a completed run, a zero count or an absent count
  // line is the check's red; a count above zero is green.
  pure def ql004Outcome(c: CountCase): str =
    if (not(c.completed)) QL_NO_RUN
    else if (not(c.countLine)) QL_RED
    else if (c.count == 0) QL_RED
    else QL_GREEN

  // The exit mapping: a finding exits 1, a green exits 0, a run that did
  // not complete exits 2 - and a red is never exit 2.
  pure def exitOf(o: str): int =
    if (o == QL_GREEN) 0 else if (o == QL_RED) 1 else 2

  // A zero or not-reached count on a witness candidate is the QL004 red,
  // and the red is a finding (exit 1), never a run error (exit 2). A
  // completed drive never exits 2 whatever the version: an unparseable
  // version string selects the witness drive and by itself never sends the
  // audit to exit 2 (the exit code is the drive outcome's alone).
  val i_ql004_red_is_a_finding = CountUniverse.forall(c =>
    and {
      implies(ql004Outcome(c) == QL_RED, exitOf(ql004Outcome(c)) == 1),
      implies(ql004Outcome(c) == QL_RED, ql004Outcome(c) != QL_NO_RUN),
      implies(and { c.completed, not(c.countLine) }, ql004Outcome(c) == QL_RED),
      implies(and { c.completed, c.countLine, c.count == 0 }, ql004Outcome(c) == QL_RED),
      implies(c.completed, exitOf(ql004Outcome(c)) != 2)
    })

  // the state machine: walks the fact universe so `quint run` exercises
  // the classifier; the invariants below are universe-quantified and hold
  // at every state regardless of the walk
  var facts: Facts

  // A state-reading witness for QL004: the fact state is inside its own
  // domain, true in every state, so the sampled witness count equals the
  // sampled trace count.
  val witness_facts_domain = facts.in(FactUniverse) == true

  action init = all {
    nondet f = FactUniverse.oneOf()
    facts' = f
  }

  action step = any {
    all {
      nondet f = FactUniverse.oneOf()
      facts' = f
    }
  }

  // the contract runs: each pins one classification fact the OCaml
  // implementation must mirror; the spec mutants die here (and under
  // `quint run --invariant`, never only one instrument)
  run r_clean_pass = all { facts' = f_clean_pass }.expect(classifyRun(facts) == S_PASSED)
  run r_clean_fail = all { facts' = f_clean_fail }.expect(classifyRun(facts) == S_FAILED)
  run r_masked_crash_did_not_run = all { facts' = f_masked_crash }.expect(classifyRun(facts) == S_DID_NOT_RUN)
  run r_zero_no_summary_did_not_run = all { facts' = f_zero_no_summary }.expect(classifyRun(facts) == S_DID_NOT_RUN)
  run r_nonzero_no_summary_did_not_run = all { facts' = f_nonzero_no_summary }.expect(classifyRun(facts) == S_DID_NOT_RUN)
  run r_timeout_did_not_run = all { facts' = f_timeout }.expect(classifyRun(facts) == S_DID_NOT_RUN)
  run r_missing_binary_did_not_run = all { facts' = f_missing_binary }.expect(classifyRun(facts) == S_DID_NOT_RUN)
  run r_failed_has_verdict = all { facts' = f_clean_fail }.expect(verdictOf(facts) == V_VERDICT)
  run r_masked_crash_no_verdict = all { facts' = f_masked_crash }.expect(verdictOf(facts) == V_NONE)
  run r_timeout_no_verdict = all { facts' = f_timeout }.expect(verdictOf(facts) == V_NONE)
  // backend provenance: an init pass is Rust evidence only; a
  // TypeScript pass is not evidence; a TypeScript failure (init error) is
  run r_init_rust_pass = all { facts' = f_clean_pass }.expect(initVerdict(B_RUST, facts) == S_PASSED)
  run r_init_ts_pass_not_evidence = all { facts' = f_clean_pass }.expect(initVerdict(B_TYPESCRIPT, facts) == S_NOT_EVIDENCE)
  run r_init_ts_error_failed = all { facts' = f_clean_fail }.expect(initVerdict(B_TYPESCRIPT, facts) == S_FAILED)
  run r_init_unpinned_not_evidence = all { facts' = f_clean_pass }.expect(initVerdict(B_UNPINNED, facts) == S_NOT_EVIDENCE)
  // 0.34 observation shapes: a reached observation is a pass, the
  // auto-checked warning line (rc 0) is a pass, the unreached driven
  // observation (rc nonzero) is the QL004 red - a failed run, never a run
  // error - and a killed run carrying an observation line is did-not-run
  run r_observation_reached_passes = all { facts' = f_observation_reached }.expect(classifyRun(facts) == S_PASSED)
  run r_observation_warning_passes = all { facts' = f_observation_warning }.expect(classifyRun(facts) == S_PASSED)
  run r_observation_driven_unreached_red = all { facts' = f_observation_driven_unreached }.expect(classifyRun(facts) == S_FAILED)
  run r_observation_driven_unreached_has_verdict = all { facts' = f_observation_driven_unreached }.expect(verdictOf(facts) == V_VERDICT)
  run r_observation_killed_did_not_run = all { facts' = f_observation_killed }.expect(classifyRun(facts) == S_DID_NOT_RUN)
  // the 0.34 auto-check shape: a real red carrying a verdict, attributed to
  // the driven checks - never the init-returns-false reading
  run r_autoinv_at_init_red = all { facts' = f_autoinv_at_init }.expect(classifyRun(facts) == S_FAILED)
  run r_autoinv_at_init_not_init_false = all { facts' = f_autoinv_at_init }.expect(not(initReturnsFalse(facts)))
  // the QL004 drive: version keying and the count-to-finding rule
  run r_drive_033_witnesses = all { facts' = f_clean_pass }.expect(driveOf(v033) == D_WITNESS)
  run r_drive_034_observations = all { facts' = f_clean_pass }.expect(driveOf(v034) == D_OBSERVATION)
  run r_drive_0341_observations = all { facts' = f_clean_pass }.expect(driveOf(v0341) == D_OBSERVATION)
  run r_drive_035_observations = all { facts' = f_clean_pass }.expect(driveOf(v035) == D_OBSERVATION)
  run r_drive_later_observations = all { facts' = f_clean_pass }.expect(driveOf(v1) == D_OBSERVATION)
  run r_drive_unknown_witnesses = all { facts' = f_clean_pass }.expect(driveOf(vUnparsed) == D_WITNESS)
  run r_ql004_zero_count_is_red = all { facts' = f_clean_pass }.expect(
    ql004Outcome({ version: V_034, completed: true, countLine: true, count: 0 }) == QL_RED)
  run r_ql004_incomplete_is_not_red = all { facts' = f_clean_pass }.expect(
    ql004Outcome({ version: V_034, completed: false, countLine: false, count: 0 }) == QL_NO_RUN)
  // the 0.33 refusal (an absent count line on a completed drive) and the
  // unparsed-version exit rule: the version string selects the witness
  // drive and never by itself sends the audit to exit 2
  run r_ql004_033_absent_count_is_red = all { facts' = f_clean_pass }.expect(
    ql004Outcome({ version: V_033, completed: true, countLine: false, count: 0 }) == QL_RED)
  run r_drive_unknown_completed_not_exit2 = all { facts' = f_clean_pass }.expect(
    and {
      driveOf(vUnparsed) == D_WITNESS,
      exitOf(ql004Outcome({ version: V_UNKNOWN, completed: true, countLine: true, count: 0 })) == 1,
      exitOf(ql004Outcome({ version: V_UNKNOWN, completed: true, countLine: true, count: 1 })) == 0
    })

  // The domain claims are checkable facts, not prose: the stated 288-cell
  // cross product, the completeness of every rc x observation row, the
  // membership of every named shape, and the inhabited branches of the
  // invariants (a domain row outside the universe leaves an invariant
  // vacuous there).
  run r_fact_universe_size = all { facts' = f_clean_pass }.expect(
    FactUniverse.size() == 288)
  run r_fact_universe_rows_complete = all { facts' = f_clean_pass }.expect(
    and {
      rowSize(RC_ZERO, OBS_NONE) == 32,
      rowSize(RC_ZERO, OBS_OBSERVED) == 32,
      rowSize(RC_ZERO, OBS_NOT_REACHED) == 32,
      rowSize(RC_NONZERO, OBS_NONE) == 32,
      rowSize(RC_NONZERO, OBS_OBSERVED) == 32,
      rowSize(RC_NONZERO, OBS_NOT_REACHED) == 32,
      rowSize(RC_NONE, OBS_NONE) == 32,
      rowSize(RC_NONE, OBS_OBSERVED) == 32,
      rowSize(RC_NONE, OBS_NOT_REACHED) == 32
    })
  run r_named_shapes_in_universe = all { facts' = f_clean_pass }.expect(
    NamedShapes.forall(f => f.in(FactUniverse)))
  run r_invariant_arms_reachable = all { facts' = f_clean_pass }.expect(
    and {
      FactUniverse.exists(f => and { f.observation == OBS_NOT_REACHED, f.rc == RC_ZERO,
                                      not(f.timedOut), not(f.emptyOutput), not(f.failureSummary) }),
      FactUniverse.exists(f => and { f.observation == OBS_OBSERVED, f.rc == RC_ZERO,
                                      not(f.timedOut), not(f.emptyOutput), not(f.failureSummary) }),
      FactUniverse.exists(f => and { f.autoInvFail, f.rc == RC_NONZERO, not(f.failureSummary) })
    })
  // The count-evidence domain delivers its stated 32 cells, and both pinned
  // versions' QL004 red arms (absent count line, zero count) exist.
  run r_count_universe_size = all { facts' = f_clean_pass }.expect(
    CountUniverse.size() == 32)
  run r_ql004_red_arms_reachable = all { facts' = f_clean_pass }.expect(
    and {
      CountUniverse.exists(c => and { c.version == V_033, c.completed, not(c.countLine) }),
      CountUniverse.exists(c => and { c.version == V_033, c.completed, c.countLine, c.count == 0 }),
      CountUniverse.exists(c => and { c.version == V_034, c.completed, not(c.countLine) }),
      CountUniverse.exists(c => and { c.version == V_034, c.completed, c.countLine, c.count == 0 })
    })

  // the contract invariants (I-*), universe-quantified so every state of
  // every bounded run checks every combination of observables. Verified
  // bounded via `quint run`; recorded as bounded, never claimed as proofs.

  // I-TOTAL: every combination of observable facts classifies to exactly
  // one state - exhaustive over the domain, exclusive by counting the
  // states the classifier can return for it
  val i_total = FactUniverse.forall(f =>
    Set(S_PASSED, S_FAILED, S_DID_NOT_RUN).filter(s => classifyRun(f) == s).size() == 1)

  // I-PASSED-REQUIRES-PROOF: passed needs a completed run - an observation
  // outcome at rc 0 with no failure summary, or rc 0 AND the run's own
  // success summary. The masked-crash shape (rc 0 with empty output) is
  // never passed, and a killed run (rc none) is never passed: no exit code
  // is not a completed run.
  val i_passed_requires_proof = FactUniverse.forall(f =>
    and {
      implies(classifyRun(f) == S_PASSED,
        and { not(f.emptyOutput), not(f.timedOut), not(f.rc == RC_NONE),
              or(and { f.rc == RC_ZERO, f.successSummary },
                 and { not(f.observation == OBS_NONE), not(f.failureSummary),
                       f.rc == RC_ZERO }) }),
      implies(and { f.rc == RC_ZERO, f.emptyOutput }, classifyRun(f) != S_PASSED)
    })

  // I-OBSERVATION-RC-KEYED: the 0.34 observation verdict is keyed on the
  // exit code (the rule): rc 0 is a pass, rc nonzero is the
  // QL004 red (failed - a finding, not a run error), rc none is
  // did-not-run, never a pass.
  val i_observation_rc_keyed = FactUniverse.forall(f =>
    implies(and { not(f.observation == OBS_NONE), not(f.failureSummary),
                  not(f.timedOut), not(f.emptyOutput) },
            and {
              implies(f.rc == RC_ZERO, classifyRun(f) == S_PASSED),
              implies(f.rc == RC_NONZERO, classifyRun(f) == S_FAILED),
              implies(f.rc == RC_NONE, classifyRun(f) == S_DID_NOT_RUN)
            }))

  // I-WARNING-NO-VIOLATION-PASSES: the 0.34 auto-checked-observation warning
  // line (`No violation found, but no trace reached <name>`, rc 0) is a
  // no-violation verdict, never did-not-run - kept distinct from the
  // observation-unreached shape, which exits nonzero
  val i_warning_no_violation_passes = FactUniverse.forall(f =>
    implies(and { f.observation == OBS_NOT_REACHED, f.rc == RC_ZERO,
                  not(f.timedOut), not(f.emptyOutput), not(f.failureSummary) },
            classifyRun(f) == S_PASSED))

  // I-OBSERVATION-VERDICT-RC-KEYED: on a completed run, an observation
  // outcome carries the lint verdict exactly when the exit code is nonzero
  // (the QL004 red); a reached observation at rc 0 is a pass with no
  // verdict.
  val i_observation_verdict_rc_keyed = FactUniverse.forall(f =>
    implies(and { not(f.observation == OBS_NONE), not(f.failureSummary),
                  not(f.timedOut), not(f.emptyOutput), not(f.rc == RC_NONE) },
            iff(verdictOf(f) == V_VERDICT, f.rc == RC_NONZERO)))

  // I-AUTOINV-NEVER-INIT-FALSE: a 0.34 auto-check failure never reads as an
  // init failure. The init-returns-false shape requires the init run's own
  // failure summary and no auto-check fact; the invariant-violated-at-init
  // fact is owned by the audit's driven checks (QL010), and the pinned
  // runner change drives init runs with `--no-invariant` under 0.34, so
  // QL007 can only fire on a genuine init failure.
  val i_autoinv_never_init_false = FactUniverse.forall(f =>
    implies(f.autoInvFail, not(initReturnsFalse(f))))

  // I-FAILED-REQUIRES-PROOF: failed needs rc != 0 AND failure evidence -
  // the run's own failure summary, an observation outcome (the `[not
  // observed]` red), or an auto-checked-invariant failure. A nonzero exit
  // with no failure evidence is did-not-run, never failed.
  val i_failed_requires_proof = FactUniverse.forall(f =>
    and {
      implies(classifyRun(f) == S_FAILED,
        and { f.rc == RC_NONZERO,
              or(f.failureSummary, or(not(f.observation == OBS_NONE), f.autoInvFail)) }),
      implies(and { f.rc == RC_NONZERO, not(f.failureSummary),
                    f.observation == OBS_NONE, not(f.autoInvFail) },
              classifyRun(f) != S_FAILED)
    })

  // I-NO-VERDICT: did-not-run produces no lint verdict - the verdict
  // outcome and did-not-run are disjoint, and only failed carries one
  val i_no_verdict = FactUniverse.forall(f =>
    iff(verdictOf(f) == V_VERDICT, classifyRun(f) == S_FAILED))

  // I-TIMEOUT: a timed-out run is did-not-run, never failed (a timeout is
  // not a pass and not a kill)
  val i_timeout = FactUniverse.forall(f =>
    implies(f.timedOut, classifyRun(f) == S_DID_NOT_RUN))

  // I-INIT-PASS-REQUIRES-RUST: an init pass is Rust evidence only
  val i_init_pass_requires_rust = BackendUniverse.forall(b => FactUniverse.forall(f =>
    implies(initVerdict(b, f) == S_PASSED, b == B_RUST)))

  // I-TS-PASS-NOT-EVIDENCE: the TypeScript [ok] shape cannot carry an init
  // pass - the same facts are what a false init reports there
  val i_ts_pass_not_evidence = FactUniverse.forall(f =>
    implies(classifyRun(f) == S_PASSED, initVerdict(B_TYPESCRIPT, f) == S_NOT_EVIDENCE))

  // I-INIT-ERROR-BOTH: an init error (a classified failure) is evidence on
  // both backends
  val i_init_error_both = FactUniverse.forall(f =>
    implies(classifyRun(f) == S_FAILED, and {
      initVerdict(B_RUST, f) == S_FAILED,
      initVerdict(B_TYPESCRIPT, f) == S_FAILED
    }))

  // I-UNPINNED-NOT-EVIDENCE: an unpinned backend produces no evidence
  val i_unpinned_not_evidence = FactUniverse.forall(f =>
    initVerdict(B_UNPINNED, f) == S_NOT_EVIDENCE)
}
