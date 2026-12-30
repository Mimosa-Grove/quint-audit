# quint-audit

Part of the Mimosa Grove family of formal verification tools.

A deterministic linter for Quint specifications. `quint-audit` reads an
existing `.qnt` file, decodes quint's own parse IR into typed OCaml
structures and reports structural findings. No LLM is involved. No
`quint verify` is invoked.

[https://mimosagrove.tech](https://mimosagrove.tech/orchard/quint-audit/)

## What it does

[Quint Studio](https://quint.sh/product) runs quality checks on the specs it generates, but so far it cannot
see hand-written specs. The Quint team has stated there is currently no conversion
path from an existing `.qnt` file into Studio's component shape.

`quint-audit` runs the [Quint LLM
kit](https://github.com/quint-co/quint-llm-kit) review checklist
against any existing `.qnt` spec, and adds checks for production
pitfalls the checklist does not cover. The names of the checks and the
rows of the report follow that checklist, so the output should read
familiarly to the Quint community. Findings
carry spans, severities, suggestions and exit codes, in a human report
and a stable JSON document. quint-audit has been built for CI.

## Why it exists

`quint verify` answers "does an invariant break within N steps?". It is
deterministic and does not make a judgement about whether the
specification is well built. Consider an action that skips a variable, a
tautological invariant, a dead branch or a missing witness. None of these
is a model-checking question. A spec can verify green and still be
vacuous or unmaintainable. `quint-audit` asks the build-discipline
questions.

The Quint LLM kit's review is a model's judgement on one spec at a time; quint-audit
is a deterministic checker, and an IR run gives byte-identical
findings for the same input and flags. Its check semantics are modelled in Quint,
verified in this repository and exercised by killed mutants. The LLM kit's
checklist is prose the model interprets. `quint-audit` follows the import
graph, attributes findings to the file that owns each one and
deduplicates; it runs at parse cost in CI, with exit codes, a JSON
schema, stable check ids and no model in the loop. The LLM kit's review is
deeper interactively: it drives the REPL, shows the state at a
violation, carries the per-action witnesses check and the conversational
fix loop; `quint-audit` is the fleet instrument beside it, not a
replacement.

|  | `quint verify` | Quint Studio checks | quint-audit | LLM kit review |
|---|---|---|---|---|
| what | bounded model checking via Apalache or TLC | quality review in the Studio app, on the specs it generates | static audit of any existing `.qnt` spec | LLM review of one finished spec |
| question | does an invariant break within N steps? | is the generated model well built? | does the spec follow the modelling discipline? | the same build-discipline question, read by a model |
| input | a typechecked spec | a spec built in Studio | any `.qnt` file | one `.qnt` file |
| output | counterexample or no-violation-in-bounds | review notes in the editor | findings with spans, severities, exit codes, JSON | a review report with fixes, from model judgement |
| where | CLI, local or CI | desktop app, GUI and terminal UI | CLI, designed for CI gates | an LLM agent, interactively |
| cost | minutes to hours per spec | interactive | about the parse time per spec | model tokens, per spec |

## How it works

1. `quint-audit` reads the spec bytes. A non-ASCII source is refused with
   the first offending byte offset. The source map indices are UTF-16
   code units; a non-ASCII character shifts every later span, so spans
   would stop naming the bytes they report.
2. It runs `quint parse --out <ir.json> --source-map <map.json>` under a
   60 s timeout. A parse failure is exit 2, never a lint report.
3. A typed decoder validates every consumed IR field. A malformed IR is
   a decode failure naming the JSON field path. The decoder never
   substitutes a default for a consumed field. Unknown IR node kinds are
   preserved: a check that needs one reports an `info` coverage gap,
   never a pass.
4. The IR checks run per module. Name resolution is module-local.
5. In `full`, the run-driving checks sample traces under a three-state
   discipline: `passed` requires a completed run - exit code 0 with the
   run's own success summary, or (on quint 0.34) an observation outcome at
   exit 0; `failed` requires exit nonzero and failure evidence - the
   failure summary, the `[not observed]` observation red or an
   auto-checked invariant; everything else is `did-not-run` and exit 2. A
   timeout is not a pass. A run that quint refuses with QNT501 because a
   quantifier ranges over an unbounded domain records an explicit skip row.
   The row reads
   `observation skipped: unbounded quantifier, QNT501, <name>`. The skip is
   per declaration. The row appears only when the refusal's line and column
   fall inside that declaration's transitive body span in the refusal's
   own file. The tie reads spans the audit recomputes
   from the source indices against the file's own bytes. Containment is
   decided on the real text layout. quint's map ends a multi-line body's
   span past its closing brace, so the map's own end position is not the
   basis. The excerpt text is not read, so a
   multi-line body, a type annotation or a shared source line ties the same
   way. A location inside two candidate spans is ambiguous and fails
   closed, so the run keeps its failure. A location binds only within its
   own file, so a refusal from another file keeps the run's failure. The
   transitive body follows the declaration's provenance. The
   unbounded-quantifier scan resolves a parameter or binder name through
   the environment bindings on its path. Each binding is a resolution
   path, and a repeated name drops only that path. The scan continues
   with the remaining bindings, so a swapped-parameter chain resolves to
   its real declaration. A chain with no surviving path is a true cycle
   and carries no unboundedness verdict. A supplied
   invariant composed in an imported module reaches the unbounded
   quantifier its own module declares, through any number of import hops.
   A qualified reference resolves through the declaring module's import
   binding. A reference resolves in the declaring module's own symbol
   table first. A declaration outside the audited module then resolves
   through the declaring module's provenance walk, with the audited unit's
   name scope as fallback. A shadowing name in the audited module
   therefore does not erase the imported declaration's skip row. A drive
   refused by another declaration's unbounded quantifier keeps the run's
   failure. An unbounded observation is the exception: its body carries the
   non-enumerable quantifier. Its drive takes the named skip row even when
   the source line is shared with a sibling declaration.
   A refusal location inside two candidate spans is ambiguous: the
   accounting fallback awards no row, and the run states the ambiguity and
   keeps its failure. The row is an info finding and never
   fails the run.
   The run's summary counts the skip rows. A skip row alone leaves the
   run at exit 0. Every other observation failure still fails the run.
   An unbounded `observation` declaration that quint auto-checks at init
   makes the init run fail with QNT501. The auditor records
   `init observation auto-check skipped: unbounded quantifier, QNT501, <name>`
   and proceeds to the auditor's own drives. Action coverage that cannot run
   because of the same refusal records
   `action coverage skipped: unbounded quantifier, QNT501, <name>`.
   The init row uses the same location tie: the refusal location must fall
   inside exactly one unit observation declaration's span, in the refusal's
   own file. A location outside every observation span or inside two spans
   fails closed. Any other init failure still fails the run, including a
   QNT501 refusal that falls inside no `observation` declaration of the
   audited unit.
   Under 0.34 the init
   runs drive `--no-invariant`,
   so a failing auto-checked invariant of the audited unit is QL010's own
   finding, never a false QL007. QL010 asks its own init run with the
   auto-check enabled, independently of the witness candidates and of
   `--invariant`, so a violated invariant of the audited unit is always a
   named fail.
6. The report prints, and the process exits 0, 1 or 2.

## Install

The opam package is
[`quint-audit`](https://github.com/ocaml/opam-repository/tree/master/packages/quint-audit):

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

Quint itself is a runtime dependency: quint 0.34.0, or quint 0.33.1
for the pre-0.34 surface (the version choice is the only comparison
the tool makes). Install quint 0.34.0:

```sh
npm i @informalsystems/quint@0.34.0 -g
```

`quint-audit` finds `quint` on PATH, or takes an explicit path with
`--quint /path/to/quint`.

Supported quint versions: 0.33.1 and 0.34.0. The typed decoder is written
against those releases' parse-IR shapes. The tool records quint's version
string in the report, and the version choice is the only comparison it
makes: the QL004 witness drive is keyed on the observed version (0.34 and
later drive `--observation` and parse the `Observations:` block; 0.33
drives `--witnesses`), compared as a parsed major.minor pair. A newer quint
that keeps the consumed fields still works. One that moves a field fails
loudly: the decode error names the JSON path, and the process exits 2.
The development corpus (see Verification) is the wider drift detector:
every check change is swept over the 75-entry published corpus before it
lands.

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

- `lint` runs the deterministic IR checks: QL001, QL002, QL003, QL006,
  QL008, QL009, QP001, QP002, QP005.
- `full` adds the run-driving checks: QL004 witnesses, the QL007 init
  execution, QL010 invariants at init, QL011 invariants after actions.
- Every `quint run` is pinned: backend, verbosity, an explicit sample
  count and an explicit step bound. The pins print with the report. A
  seeded run still passes the sample count explicitly, because quint
  drops its default to 1 when a seed is supplied.
- `--invariant NAME` (repeatable) names `val` or `invariant`
  declarations to evaluate as invariants. Under quint 0.34 and later the
  invariants of the audited unit are auto-checked at init as well. QL010
  then reports a named failure whether or not a name was supplied. An
  imported invariant is named with its declaring module. A pass row names
  an imported-only set that was evaluated and passed. A set containing a
  local declaration reports a plain pass.
- If the unit's IR cannot resolve a pass row's declaring module, the row
  states that. Under 0.33 nothing is auto-checked: without a supplied
  name, QL010 and QL011 report not-evaluated.
- QL010 reports a not-evaluated row instead of a reading when it has none
  to report, with three wordings and three routes. The census wording
  ("no `--invariant` declaration was supplied") fires when no name was
  supplied and the audited unit declares no evaluable `invariant`
  declaration. The census counts `invariant` declarations, so a unit of
  nullary `val` declarations takes that row even though a supplied
  `--invariant` name evaluates a `val` as a separate reading. The
  supplied-name wording ("no supplied `--invariant` name resolves in the
  audited unit's scope") fires when names were supplied but this module's
  audited unit does not host them - the row states this module's own
  reason and never claims no name was supplied. A unit with no run to
  drive takes the run wording below: its init cannot establish a state,
  and the hostability reason is the exit-2 usage diagnostic, never a row.
  The run wording ("init did not establish a state") fires when the init
  run fails for any reason,
  including a parse-only declaration that quint's typecheck rejects. That
  declaration need not belong to the audited unit: an unimported
  sibling module, or a module reached only through a qualified import,
  stops the same run, and QP005 of the audited module reports that
  module's own coverage rows, so it does not disclose the failure. A
  unit carrying both an evaluable and a parse-only declaration takes
  the run row the same way.
- A supplied `--invariant` name resolves over the audited unit: the
  names a quint drive for the entry module resolves without a prefix.
  Three routes reach names without a prefix: `import M.*` and the
  instance form `import M(args).*`, which provide every name of the
  module, and a re-export declared by a module the drive can reach. A
  re-export is a name-provider: `export M.*` provides every name of M's
  namespace, and `export M.name` provides that one name and never the
  whole module, so an evaluable declaration the export does not name
  stays outside the unit. quint resolves a chain of re-exports, so the
  unit follows every re-export it can reach. A qualified
  import or an aliased instance stays outside the unit unless a
  re-export names it; `export N.*` resolves to the aliased module. Where
  a module-local alias and a top-level module share a name, the unit
  follows quint's own resolution and never tie-breaks; an export that
  resolves to no module is an analysis error. An
  imported invariant a supplied name resolves is reported with its
  declaring module.
- A supplied name is evaluated per unit: the audit drives every module
  of the file whose audited unit hosts the name and can run, and reports
  each verdict against that unit. A module whose audited unit does not
  host the name, drivable or not, skips the name instead of refusing the
  run, so a drivable sibling whose unit lacks the name never vetoes a
  name another unit hosts: its QL010 and QL011 rows state that no
  supplied name resolves there, while a module with no run to drive
  states the run wording. A supplied name is never silently
  dropped: when no drivable unit of the file hosts it - every module
  that declares it has no run to drive, say - the audit is the usage
  error naming no invariant of the audited unit, and a name that
  resolves nowhere is the same usage error.
- A module whose audited unit has no `init` action has no run to drive, so
  supplied-name resolution skips it. The unit is the entry module's own
  names plus the names its unqualified imports and their re-exports
  provide. A declaration named `init` that is not an action - a nullary
  `val init`, say - does not make the module hostable: quint refuses to
  drive the name (QNT501). When no module in the file has an `init` action,
  the supplied name is a usage error naming the module that cannot host the
  run and the reason.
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
[`docs/report-schema.json`](docs/report-schema.json). Field names are
fixed. `findings` is the flat, deduplicated list; `sources` carries the
same rows grouped by the file that owns them; `dedup` states the
emitted, reported and removed counts, so the report reconciles its own
counts. On IR runs (`lint`), the `findings` array and `summary` are
byte-identical across runs on the same input; `parse_ms` is a
wall-clock field and varies. A sampled run (`full`) is reproducible
only with an explicit `--seed`; without one, sampled findings vary
between runs by design. A QNT501 skip row is an `info` finding. The
summary's `info` count carries it. The summary's `skipped` field counts
skipped check rows across all modules (deferred, requires-run and
out-of-scope rows), not the QNT501 skip rows.
The JSON contract is part of the product: CI gates parse it, not the
human text.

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
spec path, the module name, the quint version, the IR sha256, the parse
time and the mode.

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

- A row shows a pass, a warn count, a fail count or a state in words:
  `deferred`, `skipped`. A skipped row is never shown as a pass. An
  observation skip row is an info coverage note with the exact receipt text.
  A skip row is a stated limitation: the receipt names the declaration
  that was not checked.
- `Top issues` lists findings as
  `check source:line:col message (suggestion)`. The suggestion is a
  hint, never a patch.
- An `info` row is a coverage note: a part of the spec the checks could
  not read. It never affects the exit code.
- Every finding names its source file. A finding in an imported module
  names the imported file, with positions in that file.
- The file you name on the command line is the entry. Its parse IR
  already carries its transitive imports, so the entry is audited as
  one unit.
- Findings are attributed to the file that owns them, deduplicated at
  report assembly: a definition reached through two import paths is
  reported once, against its defining file.
- The step-reachability question (QL009) applies to the modules the
  file you named defines. A library module reached through an import
  is not asked for a `step`; its QL009 row is reported as `skipped` -
  the question was not asked of that module, and a skipped row is
  never a pass.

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

`K_LO` and `K_HI` are `pure def` declarations with literal bodies, so
QL006 traces every reference transitively and finds no state variable
and no constant. The property can never fail, so as an invariant it is
vacuous. It documents a ratified band, which is a comment's job. The
fix: state a property of the model state, or move the band note into a
comment.

The warn:

```quint
val t0 = pmin < pmax
```

`pmin` and `pmax` are state variables, so this property does read state.
But it only compares two atoms, so QL006 classifies it as a bound check:
a proxy, warn-only, stated as such in the row. The fix: add a structural
invariant over the model state, or accept the warn if the bound is the
intended property.

## The check catalogue

The baseline names match the
[Quint LLM kit](https://github.com/quint-co/quint-llm-kit)
`quint-modeling` review checklist, so a Quint community reader recognises
every row. Ids are additive and stable: `QLnnn` for the checklist
baseline, `QPnnn` for the production-pitfall additions. Ids are never
renumbered.

### IR checks (run by `lint`)

| id | detects | provenance | default severity | how to fix |
|---|---|---|---|---|
| QL001 | thin actions: an action body that is not an all/any composition; business logic embedded in an assignment; a no-op fallback branch; a call to a state-reading def | LLM kit checklist | warn | wrap guards and assignments in `all { ... }`; lift logic into a `pure def`; disable the unused action |
| QL002 | raw string literals compared with `eq`/`neq` or assigned into state, where a sum type is the modelling rule | LLM kit checklist | warn | model the choice as a sum type |
| QL003 | vars always assigned together across two or more actions: a record-grouping candidate | LLM kit checklist | warn | consider one record. The census is textual; a helper action's assignments are invisible |
| QL006 | invariants that assert nothing: a body referencing no state variable and no constant is a fail (tautology); const-only is a warn (premise-check candidate); an unanalysable dependency is a warn; a literal bound check only is a warn | LLM kit checklist | fail / warn | assert a property of the model state |
| QL008 | a leaf action that does not assign every var a primed value | LLM kit checklist | warn | add the suggested stutter `x' = x.` |
| QL009 | a module with no `step`; a step body that is not an `any` composition of action calls; an action not reachable from `step` | LLM kit checklist | warn | `action step = any { ... }`; add missing actions to the step branches |
| QP001 | property bodies that are constant `false` or constant `true` (void property), decided by a truth-table classification; an unclassifiable body is an `info` coverage gap | production pitfalls | fail | remove the contradiction; assert something that can fail |
| QP002 | a `pure def` or `pure val` that reads a state variable. The audit's classification rule is reads-a-parameter, and it reads the parse IR; quint's typechecker rejection of the parameterised shapes (QNT200) is an upstream fact, not this check's basis. The nullary `pure def` shape typechecks on 0.33.1, and this check catches it early, on parse-only input. Parameterised `val` and `pure val` are QNT200-rejected upstream while the audit admits them as QP001 subjects: a parse-only class, recorded here and in spec/README.md | production pitfalls | fail | make it a non-pure def, or pass the value as a parameter |
| QP005 | coverage rows: every declaration no property check asks is disclosed as an `info` row with a null `owner` - a gated property qualifier that reads a parameter (`pure def`, `invariant`, `observation`), a non-property qualifier (`run`, a plain `def`, `action`), an unknown qualifier, a never-seen declaration kind. Never affects the exit code; the row claims no ownership (the ownership rule) | the coverage contract (spec/irdecode.qnt) | info | give the class an owning property check, or accept the disclosed gap |

QL009 follows calls to module actions: reachability is the forward
closure of `step` over those calls, and a call cycle is traversed. A
`nondet` prefix decodes as a `let`, so the step shape is found through
let binders. The check classifies the modules defined in the file you
named: a module reached only through an import is not a runnable unit
and gets a `skipped` step-reachability row, not a pass.

### Run-driving checks (run by `full`)

| id | detects | provenance | default severity | how to fix |
|---|---|---|---|---|
| QL004 | no state-reading `val` can serve as a witness; a witness reached in zero sampled traces; an action never exercised in the sampled traces | LLM kit checklist | fail / warn | add witness vals that read state; exercise the flagged actions |
| QL007 | a module with no `init`; a var not assigned exactly once in `init`; an `init` that returns false or errors when executed | LLM kit checklist | fail | `action init = all { ... }` assigning every var exactly once |
| QL010 | an invariant of the audited unit that is false at the initial state, naming the invariant and, when it is imported, its declaring module (and quoting the state when the driven counterexample prints one) | LLM kit checklist | fail | fix the init state or the invariant |
| QL011 | an invariant violated after some action, naming the action, the invariant and the state. Sampled, per the wording rules above | LLM kit checklist | fail | fix the action or the invariant; stress-test with `quint run` |

Any run-driving check skips a declaration when quint refuses the run with a
non-enumerable set (QNT501). The skip names the declaration and states the
reason. It is an info finding, so it never changes the exit code.
A declared `observation` auto-check refused with QNT501 at init records the
init skip row, and the audit proceeds to its own drives. Action coverage
that cannot run for the same reason records a named skip row.

QL004 zero counts are ambiguous by construction: zero also covers a
false `init`, a deadlock and a not-evaluated witness. The report says
so; a zero is never read as proof of a dead witness. The kit's
checklist asks for one witness per major action; that per-action
verdict is deferred (see Scope limits).

### Deferred and out of scope

- QL005 (right abstraction): not decidable over the IR. Deferred.
- QL004's per-action witness verdict (one witness per major action):
  witness presence and dead-witness detection ship in v0.1.0; the
  per-action mapping is deferred to v0.1.1 (see Scope limits).
- QP004 (a `val` after the module's closing brace): needs a source
  text scan. Deferred to v0.1.1.
- QP006-QP011: six invocation, verify and environment properties,
  deferred: they need `quint verify`, the typechecker or the source
  text, not the parse IR. QP003 (forward references) is
  dead over quint 0.33.1: the parser toposorts declarations before the
  IR is written.

### Coverage rows and the horizon registry

Every declaration no property check asks is disclosed as an `info`
coverage row (QP005) with a null `owner` - the row claims no ownership:
an exemption from coverage requires a named check that asks the class
the property question, and a check that asks a different question is not
an owner. The emitted rows: a parameter-reading `pure def`, `invariant`
or `observation` (the audit's classification rule is reads-a-parameter;
quint's QNT200 rejection of the shape is an upstream fact); a `run`, a
plain `def` and an `action`; an unknown qualifier; and a never-seen
declaration kind. The known non-subject kinds (`const`, `var`,
`typedef`, `import`, `instance`, `assume`) and an unqualified `def` are
owed rows: recorded here and in
[`spec/README.md`](spec/README.md), not yet emitted.

The three unowned classes (`run`, a plain `def`, `action`) are the
coverage-horizon registry's machine-checked debt
([`docs/coverage-horizons.jdn`](docs/coverage-horizons.jdn)). The
`quint-audit-horizons` lint (`bin/horizon_lint.ml`, run as the
`coverage-horizons` CI job) fails - exit 1, red by design - while any
row survives with no owner and an undischarged horizon. A row is
retired only when a check that asks the class the property question
exists and the horizon is discharged with the discharging check and
date in the row itself. The lint verifies every owner and discharge
claim: the check must be registered, must own the row's class for the
property question and the discharge date must be a calendar date.

The row grammar is strict and fails closed: a field is a row-item key,
a quoted value is never re-read for field names, a field name with no
value, a repeated field name or an unclosed value is malformed and
`:horizon` must be non-empty. A malformed registry is exit 2, never a
partial parse.

## Scope limits

- **No typechecking.** `lint` reads the parse IR only. A spec with a
  mode error can lint and exit 0: `val g = b`, where `b` is an action,
  parses and lints with no fail, while `quint typecheck` rejects it. Run
  `quint typecheck` separately; it is not this tool's job. QP002 catches
  one mode-error class early, on parse-only input; the rest are
  invisible here.
- **Runtime results are sampled, not exhaustive.** Only a violation is
  conclusive. Absence of a counterexample is never reported as a proof,
  and the run count, max steps, backend and seed print with every
  sampled result.
- **Non-enumerable quantifiers are not checked.** An `observation`
  declaration or a supplied `--invariant` name whose quantifier spans a
  non-enumerable set takes a named skip row. The row appears only when the
  QNT501 refusal's location falls inside that declaration's span, in the
  refusal's own file. The spans are recomputed from the source indices
  against the file's own bytes. A location inside two candidate spans is
  ambiguous and fails closed. The init row and the accounting fallback read the
  same location tie. The init row ties to the one unit observation span
  that contains the refusal. The accounting fallback awards no row when
  the refusal falls inside two candidate spans, and the run states the
  ambiguity. An unbounded observation whose drive another unbounded
  quantifier refuses still takes its own row, unless the refusal falls
  inside two candidate spans. A supplied name's closure
  follows its declaring module across imports, through any number of hops.
  A declaration outside the audited module resolves through its own
  provenance before the audited unit's name scope. A shadowing name of
  the audited unit does not erase the row. The scan resolves parameter
  and binder chains per path. A repeated name drops that path and the
  remaining bindings continue. A true cycle carries no unboundedness
  verdict. A QNT501 whose location falls inside no such declaration
  reports the failure unchanged.
- **The per-action witness verdict is deferred.** QL004 reports witness
  presence and dead witnesses from trace counts. Whether each major
  action has a witness is not decided structurally, and the sampled
  coverage row is an advisory.
- **Composition blind spot.** QL003 and QL007 census assignment
  statements in the analysed action's own body, so an assignment made by
  a helper action it calls is invisible. QL008 is not limited this way:
  it follows calls to module actions recursively. QL009 is a
  reachability closure over those calls.
- **Thinness credit is bounded.** A wrapper calling an action whose body
  is a conditional over all branches, rather than a top-level `all`/`any`
  composition, is not credited. The follow is one level: the callee's
  body is inspected, never its callees.
- **Proxy checks are warn-only and say so.** QL002, QL003 and the
  bound-check half of QL006 are mechanical proxies. The report line
  states the proxy.
- **Module-local resolution.** A reference that resolves through an
  import is outside the model. Cross-module analysis is out of scope.
- **Non-ASCII input is refused.** The correction layer is a named
  non-goal until it is designed.
- **The quint contract is structural.** A quint upgrade that keeps the
  consumed fields passes. A semantic change that keeps the fields is
  invisible; the pin and the corpus bound this, they do not remove it.
- **IR table consistency is outside the input contract.** The decoder
  validates every consumed field and cross-checks those fields against
  the source map. It does not cross-check the IR's `table` entry against
  node kinds. A doctored IR with a retargeted table entry is outside the
  input contract (quint 0.33.1 parse output only) and can misattribute a
  QP002 variable or hide a QL006 finding.
- **QL010's output-prefix parsing reads fixed prefixes from quint's own
  output.** The 0.34 attribution reads the violated-invariant names
  from the violation block's cross-mark lines. It reads the evaluated
  names from the `Checked invariants:` summary line. Any output line
  carrying those prefixes would be read as a name. No injection is
  constructible: an invariant name is a quint identifier. Quint's own
  run output is the only producer of the prefixes at the pinned
  verbosity.

## Verification

- **A 612-test suite** (`opam exec -- dune test`): fixture pairs for every check
  (a violating fixture and a clean fixture), decoder refusal cells for
  every schema class the decoder models and every class it refuses,
  plus exit-code fixtures for 0, 1 and 2. 612 cells run under quint
  0.34.0; under 0.33.1 the sixty-two 0.34-only cells skip, so 550 run.
- **The published quint-corpus repository of real Quint files**
  ([Mimosa-Grove/quint-corpus](https://github.com/Mimosa-Grove/quint-corpus))
  holds 75 entries. 47 first-party, 18 third-party (ChonkyBFT,
  cosmwasm-to-quint and quint's own examples) and 10 synthetic. The
  eight 0.34.0 synthetic entries parse under quint 0.34.0; 0.33.1
  refuses them at parse (QNT000). A full-corpus sweep runs under
  0.34.0; the 0.33.1 sweep asserts the eight refusals. The CI workflows
  do not sweep the corpus: they install both pinned versions and run
  the suite under each. The sweep is a development-time gate; corpus
  entries are never edited to reduce findings, so the counters stay
  comparable across releases.
- **Every check premise is verified against the quint 0.33.1 source.**
  QP003's premise does not hold (the parser toposorts declarations), so
  the check is not emitted.
- **The spec-to-cell mirror is regression-checked.** The map in
  [`docs/spec-cell-map.jdn`](docs/spec-cell-map.jdn) covers every `i_*`
  invariant in the three specs, and the `sync` test group fails when a
  row, an invariant or a cell name drifts.

## quint-audit specs itself

The verification core of this tool is written in Quint, spec-first: the
OCaml code was written against these specs, not the other way round.
They live in [`spec/`](spec/):

- `qcalc.qnt` - the QP001 truth-table calculus: soundness and refusal
  invariants for the property classifier.
- `rundisc.qnt` - the three-state run discipline: which observable facts
  of a quint invocation may produce a lint verdict, and which may not.
- `irdecode.qnt` - the typed-decode contract: span and source
  attribution rules, declaration kinds and the reporting set.

Each spec is typechecked, run-tested and bounded-model-checked under
quint 0.33.1 and 0.34.0. Each carries planted mutants, and a mutant
counts as killed only when both instruments fail: a violated invariant
under `quint run` and a failing spec run under `quint test`. The full
record is in [`spec/README.md`](spec/README.md).

The repo's own specs are audited too. `qcalc.qnt` and `rundisc.qnt`
are corpus entries. A release is gated on a clean lint of `spec/`
under the released binary, recorded with the release.

Unit scope: findings name the file that owns them and appear once, even
when one definition is reached through more than one import path. QL009
asks its runnable-unit question of the modules the named file defines,
so a module reached solely through an import gets a `skipped`
step-reachability row, not a pass; linting that module directly keeps
its warn.

## Licence

AGPLv3. The full licence text is in [`LICENSE`](LICENSE).

The AGPL licence governs the linter's own code only. Findings it
produces and the specs it analyses are not derivative works of the
linter and are unaffected by its licensing terms - proprietary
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
