# quint-audit

Part of the Mimosa Grove family of formal verification tools.

A checker for [Quint](https://github.com/quint-co/quint) specifications.
You point it at an existing `.qnt` file. It reads the file, applies its
built-in checks and reports what it finds. No AI model is involved, and
it does not run the model checker.

[https://mimosagrove.tech](https://mimosagrove.tech/orchard/quint-audit/)

## What it does

[Quint Studio](https://quint.sh/product) runs quality checks on the
specifications it generates. It cannot yet read a hand-written
specification file, and the Quint team has said there is no conversion
path today.

quint-audit fills that gap. It runs the [Quint LLM
kit](https://github.com/quint-co/quint-llm-kit) review checklist against
any existing `.qnt` file, plus extra checks for pitfalls the checklist
does not cover. The check names and the report rows follow the
checklist, so the output reads familiarly to the Quint community. Every
finding says where in the file it sits, how serious it is and what to do
about it. The same output is available as a stable JSON file for
automation. The file-only checks run in about the time a parse takes.
The run-driving checks take minutes.

## Why it exists

Quint's own verifier answers one question: can the behaviour described
in the specification go wrong within a limited number of steps? That is
a different question from "is this specification well built?". A
specification can pass the verifier and still be badly built. An action
that quietly skips a variable, a property that can never fail, an
unreachable step and a missing example are all invisible to it.
quint-audit asks those
building-quality questions.

The LLM kit's review answers the same questions by having an AI model
read the specification. quint-audit is a plain program: the same input
always produces the same report. Its checking rules are themselves
written as Quint specifications and tested. It follows how files
reference each other, and it attributes each finding to the file that
owns it. The file-only checks run in about the time a parse takes, which
suits automation. The run-driving checks take minutes.

|  | `quint verify` | Quint Studio checks | quint-audit | LLM kit review |
|---|---|---|---|---|
| what | bounded model checking via Apalache or TLC | quality review in the Studio app, on the specs it generates | static audit of any existing `.qnt` spec | LLM review of one finished spec |
| question | does an invariant break within N steps? | is the generated model well built? | does the spec follow the modelling discipline? | the same build-discipline question, read by a model |
| input | a typechecked spec | a spec built in Studio | any `.qnt` file | one `.qnt` file |
| output | counterexample or no-violation-in-bounds | review notes in the editor | findings with spans, severities, exit codes, JSON | a review report with fixes, from model judgement |
| where | CLI, local or CI | desktop app, GUI and terminal UI | CLI, designed for CI gates | an LLM agent, interactively |
| cost | minutes to hours per spec | interactive | parse time for the file checks; minutes for the run checks | model tokens, per spec |

The LLM review does more when a person drives it: it explores
interactively, shows the state at a violation and suggests fixes.
quint-audit is the fast, repeatable instrument beside it, not a
replacement.

## How it works

1. quint-audit reads the specification file directly. If the file contains
   text it cannot handle, it stops and reports exactly where the problem
   is.
2. It asks the quint tool to read the same file into a structured form.
   If that step fails, quint-audit stops and says so.
3. It checks the structured form for anything unexpected. It never
   invents a missing piece, and anything it does not recognise is
   reported, never ignored.
4. It applies its built-in checks to each part of the specification.
5. Some checks need to watch the specification run. In `full`
   mode, quint-audit runs it several times and watches what happens. A
   check passes only when it has watched a complete and successful run.
   A check fails when it has watched the run fail. Anything else counts
   as did-not-run, and a run that takes too long is never a pass.

   Sometimes the tool underneath refuses to run part of the
   specification, because that part describes something too large for it
   to work through. When that happens, quint-audit does not guess and
   does not hide it. The report gains a line naming the skipped part and
   the reason. The remaining checks carry on, and the run still counts as
   finished.

   The skip note is attached carefully. quint-audit works out which part
   of the file the refusal belongs to by reading the file's own text, not
   by trusting a second-hand map. If a refusal could belong to two parts,
   the note is withheld and the failure stands. A refusal in one file
   never becomes a note about a different file. A skipped part never
   turns a failing run into a passing one; it only adds the note.
   The exit code tells a machine what happened. Zero means the audit
   ran with no failing findings. One means it found problems. Two means
   it could not run.

6. Finally, the report prints, and the process exits 0, 1 or 2.

## Install

The opam package is
[`quint-audit`](https://github.com/ocaml/opam-repository/tree/master/packages/quint-audit).
The opam repository carries version 0.2.2 today; the 0.3.0 submission is
in progress:

```sh
opam install quint-audit
```

To build from a checkout instead, you need OCaml 5.3, dune and opam:

```sh
opam install . --yes
```

Or build without installing:

```sh
opam exec -- dune build
# binary: _build/default/bin/quint_audit_cli.exe
```

Quint itself is a runtime dependency: quint 0.34.0, or quint 0.33.1 for
the older surface. Install quint 0.34.0:

```sh
npm i @informalsystems/quint@0.34.0 -g
```

`quint-audit` finds `quint` on PATH, or takes an explicit path with
`--quint /path/to/quint`.

Supported quint versions: 0.33.1 and 0.34.0. The tool records which
version it used in the report. A newer quint keeps working as long as it
reports the same structure. If that structure changes, quint-audit stops
and names the difference, instead of reporting nonsense. Before any
change to the checks, the tool is re-run over a published library of 75
real specification files, so drift is caught early.

## Usage

```sh
quint-audit lint path/to/spec.qnt
quint-audit lint --format=json path/to/spec.qnt
quint-audit lint --fail-on=warn path/to/spec.qnt
quint-audit lint --quint /path/to/quint path/to/spec.qnt

quint-audit full path/to/spec.qnt
quint-audit full --max-samples 10 --max-steps 20 --seed 0x2 \
  --invariant=i_safety path/to/spec.qnt
```

- `lint` runs the checks that only read the file. They are fast and need
  no run.
- `full` adds the checks that watch the specification run.
- Every run quint-audit performs is recorded in the report: which tool
  backend, how many sample runs, how many steps each explores. Nothing
  about a run is left unstated.
- `--invariant NAME` (repeatable) names a property to check while the
  specification runs. Under quint 0.34 the specification's own stated
  properties are checked at the start as well. A property defined in
  another file is reported with the file that owns it.
- A named property can live in another file and still be checked: the
  checker follows the references the specification declares, the way
  quint itself does. It refuses to guess when a name could mean two
  things.
- A property check that had nothing to evaluate reports why. The report
  names one of three reasons: no property was supplied, the property is
  not in this file, or the run could not start. The report always states which of the three.
- A named property is checked in every file that declares it and can
  run. A file that declares the property but has no run to start reports
  that fact; a file without the property reports that instead. No named
  property is ever silently dropped: when nothing can check it, the
  audit stops with a clear usage error.
- `--run-timeout SECONDS` bounds one quint run (default 120).

### Exit codes

| code | meaning |
|---|---|
| 0 | no finding at or above the gate threshold |
| 1 | at least one finding at or above the threshold. The default threshold is `fail`; `--fail-on=warn` lowers the threshold and also fails on warnings |
| 2 | the audit could not run: usage error, missing quint, non-ASCII input, parse failure, typed decode failure, a run that did not execute or an internal error |

Exit 2 never means a spec violation. A gate can distinguish "the spec
violates the rules" from "the linter could not run".

### Machine-readable output

`--format=json` emits a stable document. The schema ships as
[`docs/report-schema.json`](docs/report-schema.json). The field names
are fixed. The JSON lists every finding once and groups the same
findings by the file that owns them, so the report's own counts
reconcile. Two runs on the same input in `lint` mode produce the same
findings and the same summary. The recorded parse time varies between
runs; it is a wall-clock measurement. In `full` mode the sampled
findings vary between runs unless you fix the random seed. A skip note
appears as an info finding and never changes the exit code. Automation
should read the JSON, not the human text.

## CI example

A GitHub Actions job that fails on findings at or above the threshold.
Exit 2 also fails the job, which is the correct outcome: a linter that
could not run should not pass a gate.

```yaml
name: quint-audit
on: [pull_request]
jobs:
  audit:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: actions/setup-node@v4
        with:
          node-version: 20
      - run: npm install -g @informalsystems/quint@0.34.0
      - uses: ocaml/setup-ocaml@v3
        with:
          ocaml-compiler: "5.3"
      - run: opam install . --yes
      - run: opam exec -- quint-audit lint spec/main.qnt
```

## Reading the report

The human report prints one block per module. A status line carries the
spec path, the module name, the quint version, the parse time and the
mode.

```
-- Spec review: surface.qnt (module Surface) --
quint 0.33.1 | ir sha256 ... | parse 1556 ms | mode ir

Structural (vs the build discipline)
  thin actions                    QL001  [✓]
  enums over strings              QL002  [⚠ 2 issue(s)]
  ...
Runtime
  init assigns all vars           QL007  [skipped (requires run)]
  ...

Differentiator checks
  literal-false property          QP001  [✗ 1 issue(s)]
  ...
```

- A row shows a pass, a warning count, a failure count, or a word:
  `deferred` or `skipped`. A skipped row is never shown as a pass. A
  skip note names the part that was not checked.
- `Top issues` lists findings as
  `check source:line:col message (suggestion)`. The suggestion is a
  hint, never a patch.
- An info row is a coverage note: a part of the spec the checks could
  not read. It never affects the exit code.
- Every finding names its source file. A finding in an imported file
  names that file, with positions in it.
- The file you name on the command line is the entry. Its imports are
  read with it, so the entry is audited as one unit.
- Findings are attributed to the file that owns them and reported once:
  a definition reached through two import paths appears one time,
  against its defining file.
- The step-reachability question applies to the modules the file you
  named defines. A library module reached through an import is not
  asked for a `step`; its row reports `skipped`, which is never a pass.

### Sampled results, never over-claimed

The run-driving checks sample traces. A violation is conclusive. The
absence of one is reported as "no counterexample observed in the runs
executed". The report states the run count, max steps, backend and seed
with every sampled result. The tool never says an invariant holds.

## Findings, walked through

Two rows from a real audit of a first-party spec (paths shortened).
`lint` on this file exits 1: one fail.

```
QL006 ticks.qnt:377:7 invariant references no state variable or
  constant (tautology over state) (assert a property of the model state)
QL006 ticks.qnt:363:7 invariant is a literal bound or type check only
  (add a structural invariant over the model state)
```

The QL009 warn row between these two is omitted from the excerpt.

The failing line:

```quint
val t1k = K_LO == 3 and K_HI == 20 and K_LO < K_HI
```

`K_LO` and `K_HI` are definitions with fixed values, so the property can
never fail: as an invariant it is vacuous. It documents a ratified
band, which is a comment's job. The fix: state a property of the model
state, or move the band note into a comment.

The warn:

```quint
val t0 = pmin < pmax
```

`pmin` and `pmax` are state variables, so this property does read state.
But it only compares two values, so the check classifies it as a bound
check: a weaker proxy, warn-only, stated as such in the row. The fix:
add a property over the model state, or accept the warn if the bound is
the intended property.

## The check catalogue

The baseline names match the
[Quint LLM kit](https://github.com/quint-co/quint-llm-kit)
`quint-modeling` review checklist, so a Quint community reader
recognises every row. The ids are stable and never renumbered: `QLnnn`
for the checklist baseline, `QPnnn` for the production-pitfall
additions.

### The file-structure checks (run by `lint`)

| id | detects | provenance | default severity | how to fix |
|---|---|---|---|---|
| QL001 | thin actions: an action body that is not an all/any composition; business logic embedded in an assignment; a no-op fallback branch; a call to a state-reading def | LLM kit checklist | warn | wrap guards and assignments in `all { ... }`; lift logic into a `pure def`; disable the unused action |
| QL002 | raw string literals compared with `eq`/`neq` or assigned into state, where a sum type is the modelling rule | LLM kit checklist | warn | model the choice as a sum type |
| QL003 | vars always assigned together across two or more actions: a record-grouping candidate | LLM kit checklist | warn | consider one record. The census is textual; a helper action's assignments are invisible |
| QL006 | invariants that assert nothing: a body referencing no state variable and no constant is a fail (tautology); const-only is a warn (premise-check candidate); an unanalysable dependency is a warn; a literal bound check only is a warn | LLM kit checklist | fail / warn | assert a property of the model state |
| QL008 | a leaf action that does not assign every var a primed value | LLM kit checklist | warn | add the suggested stutter `x' = x.` |
| QL009 | a module with no `step`; a step body that is not an `any` composition of action calls; an action not reachable from `step` | LLM kit checklist | warn | `action step = any { ... }`; add missing actions to the step branches |
| QP001 | property bodies that are constant `false` or constant `true` (void property), decided by a truth-table classification; an unclassifiable body is an `info` coverage gap | production pitfalls | fail | remove the contradiction; assert something that can fail |
| QP002 | a `pure def` or `pure val` that reads a state variable. The audit's classification rule is reads-a-parameter, and it reads the parse IR; quint's typechecker rejection of the parameterised shapes (QNT200) is an upstream fact, not this check's basis. The nullary `pure def` shape typechecks on 0.33.1, and this check catches it early, on parse-only input. Parameterised `val` and `pure val` are QNT200-rejected upstream while the audit admits them as QP001 subjects: a parse-only class, recorded in the declaration disposition map in `spec/README.md` | production pitfalls | fail | make it a non-pure def or pass the value as a parameter; for a `pure val`, drop `pure` or remove the state read |
| QP005 | coverage rows: every declaration no property check asks is disclosed as an `info` row with a null `owner` - a gated property qualifier that reads a parameter (`pure def`, `invariant`, `observation`), a non-property qualifier (`run`, a plain `def`, `action`), an unknown qualifier, a never-seen declaration kind. Never affects the exit code; the row claims no ownership (the ownership rule) | the coverage contract (spec/irdecode.qnt) | info | give the class an owning property check, or accept the note as the accurate statement that nothing checks it yet |

QL009 follows the calls an action makes. A step must be able to reach
every action, and the checker follows those links, including through
helper indirection and call cycles. It asks the question only of the
modules the file defines; a module used as a library gets a skipped
row, which is never a pass.

### Run-driving checks (run by `full`)

| id | detects | provenance | default severity | how to fix |
|---|---|---|---|---|
| QL004 | no state-reading `val` can serve as a witness; a witness reached in zero sampled traces; an action never exercised in the sampled traces | LLM kit checklist | fail / warn | add witness vals that read state; exercise the flagged actions |
| QL007 | a module with no `init`; a var not assigned exactly once in `init`; an `init` that returns false or errors when executed | LLM kit checklist | fail | `action init = all { ... }` assigning every var exactly once |
| QL010 | an invariant of the audited unit that is false at the initial state, naming the invariant and, when it is imported, its declaring module (and quoting the state when the driven counterexample prints one) | LLM kit checklist | fail | fix the init state or the invariant |
| QL011 | an invariant violated after some action, naming the action, the invariant and the state. Sampled, per the wording rules above | LLM kit checklist | fail | fix the action or the invariant; stress-test with `quint run` |

Any run-driving check skips a part of the specification when the tool
underneath refuses to run it because that part is too large to work
through. The skip names the part and states the reason. It is an info
finding and never changes the exit code.

QL004 zero counts are ambiguous by construction: zero also covers a
failing start, a stuck run and a never-run witness. The report says so;
a zero is never read as proof of a dead witness.

### Deferred and out of scope

- QL005 (right abstraction): not decidable over the IR. Deferred.
- QL004's per-action witness verdict: witness presence and dead-witness
  detection ship now. The per-action mapping is deferred (see Scope
  limits).
- QP004 (a `val` after the module's closing brace): needs a capability
  the tool does not have yet, reading the file's own text layout.
  Deferred, with no target release. The id stays reserved.
- QP006-QP011: six invocation, verify and environment properties,
  deferred: they need `quint verify`, the typechecker or the source
  text, not the parse IR. QP003 (forward references) is
  dead over quint 0.33.1: the parser toposorts declarations before the
  IR is written.

### Coverage rows and the horizon registry

Every part of the specification that no check reads is listed in the
report as an information note. The note claims no ownership: it says
that this part is not being checked by anyone, and that is all it says.
The list of such gaps is tracked in a file
([`docs/coverage-horizons.jdn`](docs/coverage-horizons.jdn)). A
separate CI job checks the list: it fails on purpose while a gap has no
named owner and no completion date. A gap closes only when a
real check takes ownership of it, and the closing is recorded in the
file itself. The file's format is strict: a malformed entry stops
everything rather than being partly read. Some kinds are known to be
missing rows; they are recorded as owed here and in
[`spec/README.md`](spec/README.md).

## Scope limits

- **No typechecking.** The `lint` checks read the structure only. A
  specification with a type error can pass lint. Run quint's own
  typechecker separately; that is its job. One narrow class of type
  error is caught early by a dedicated check (QP002).
- **Run results are samples, not proofs.** Only a failure is
  conclusive. "No counterexample observed" is not "always safe", and
  the report says so every time it reports a sampled result.
- **Very large sets are not checked.** When a part of the
  specification describes something too large to list, the checker
  skips it and names the part. The note appears only when the checker
  is sure which part the failure belongs to. It works that out from the
  file's own text. When two parts could claim the same failure, it
  withholds the note and reports the failure. A failure in one file
  never becomes a note about another. A property named from another
  file is traced to the file that declares it. A skip note never
  changes a failing answer into a passing one.
- **The per-action witness verdict is deferred.** The witness checks
  report presence and dead witnesses from the observed runs. Whether
  every major action has a witness is not decided yet, and the sampled
  coverage row is an advisory.
- **The assignment census reads the action's own text.** An assignment
  made by a helper the action calls is invisible to it. The checks that
  follow calls do not have this limit.
- **Thinness credit is bounded.** An action stays thin even when it
  hands all its work to another action one level down. The checker
  looks one level, no further.
- **Proxy checks are warn-only and say so.** Some checks are
  mechanical proxies for a deeper question. The report line states the
  proxy.
- **Cross-file analysis is bounded.** A reference resolved through an
  import is outside the model. The checks read each module on its own.
- **Non-ASCII input is refused as it stands.** The tool does not attempt
  to fix or rewrite such input. That is a decision, not an omission: a
  silent fix could change what the specification means.
- **The quint contract is structural.** A quint upgrade that keeps the
  structure the tool reads keeps working. A semantic change that keeps
  the structure is invisible; the version pin and the corpus sweep
  bound this, they do not remove it.
- **Trusting quint's own output.** The checker reads certain fixed
  headings in quint's own run output to attribute results. Only
  quint's own output produces those headings at the pinned settings,
  so no input file can forge them.

## Verification

- **A 612-test suite** (`opam exec -- dune test`): every check has a
  violating fixture and a clean fixture, plus refusal and exit-code
  cells. 612 cells run under quint 0.34.0; under 0.33.1 the
  sixty-two 0.34-only cells skip, so 550 run.
- **The published quint-corpus repository of real Quint files**
  ([Mimosa-Grove/quint-corpus](https://github.com/Mimosa-Grove/quint-corpus))
  holds 75 entries: 47 first-party, 18 third-party and 10 synthetic.
  The tool is swept over the full corpus on every change, and corpus
  entries are never edited to reduce findings, so the counts stay
  comparable across releases.
- **Every check premise is verified against the quint 0.33.1 source.**
  One planned check's premise did not hold, so it is not emitted.
- **The spec-to-cell mirror is regression-checked.** The map in
  [`docs/spec-cell-map.jdn`](docs/spec-cell-map.jdn) covers every
  invariant in the three specs. A test fails when a row, an invariant
  or a cell name drifts.

## quint-audit specs itself

The rules this tool applies are themselves written as Quint
specifications, and the program was written to match them. They live in
[`spec/`](spec/). The three files cover the property classifier, what a
run may prove, and how findings attach to places in the file.

Each spec is typechecked, run-tested and bounded-model-checked under
both supported quint versions. Each carries deliberately broken copies.
A broken copy counts as caught only when two independent instruments
fail it. The full record is in [`spec/README.md`](spec/README.md).

The tool's own specification files are audited by the tool itself. A
release is gated on a clean audit of them under the released binary.

Unit scope: findings name the file that owns them and appear once, even
when one definition is reached through more than one import path. The
step-reachability question is asked of the modules the named file
defines. A library module gets a skipped row, not a pass. Linting that
module directly keeps its warn.

## Licence

AGPLv3. The full licence text is in [`LICENSE`](LICENSE).

The AGPL licence governs the linter's own code only. Findings it
produces and the specs it analyses are not derivative works of the
linter and are unaffected by its licensing terms. Proprietary
codebases and CI pipelines can run `quint-audit` with no obligation
beyond the tool itself. The copyleft obligation falls only on those who
modify and redistribute the linter (or serve a modified version), which
is the contribution-back mechanism by design.

## Credits

- [Quint](https://github.com/quint-co/quint) by Informal Systems: the
  language, the parser IR this tool decodes and the runtime that drives
  the `full` checks. Apache-2.0.
- The [Quint LLM kit](https://github.com/quint-co/quint-llm-kit)
  `quint-modeling` review checklist: the baseline of this tool's check
  catalogue and the report row names. Apache-2.0. quint-audit adopts the
  published checklist's row labels and review ideas; no kit code is
  included. The kit is Apache-2.0, which permits this use; quint-audit
  itself is AGPLv3 and is an independent implementation.
- The production-pitfall checks (QP001, QP002) come from recorded
  pitfalls hit while building and verifying Quint models in production.

## AI assistance

The code in this repository was written with the assistance of a large language model and reviewed by its maintainer.
