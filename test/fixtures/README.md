# Test fixtures

Synthetic Quint specifications (generated, no real user specs) and the IR and
source map recorded from `quint parse` 0.33.1. Each fixture with a recorded
IR pairs `specs/<name>.qnt` with `ir/<name>.json` (parse IR) and
`ir/<name>-map.json` (source map).

Generation, from the repository root:

```sh
quint parse --out test/fixtures/ir/<name>.json \
  --source-map test/fixtures/ir/<name>-map.json \
  test/fixtures/specs/<name>.qnt
```

After parsing, rewrite the map's `sourceIndex.0` value to the stable relative
path `fixtures/specs/<name>.qnt`. Quint records the absolute path it was
given; the rewrite makes the committed fixture path-independent. The
tests read the recorded `sourceIndex.0` value and pass it to the decoder, so
the relative value is exercised, not special-cased.

`bad_parse.qnt` and `bad_nonascii.qnt` are input-contract fixtures and have
no recorded IR.

`imported_ok.qnt`, `imported_short.qnt`, `unit_helper.qnt`, `unit_entry.qnt`,
`unit_leaf.qnt`, `unit_mid.qnt` and `unit_chain_entry.qnt` are pipeline
fixtures for the decode, import-attribution and entry-scope cells. They
resolve each other by relative import, so they are parsed live by the
pipeline tests and carry no recorded IR.

`full_clean.qnt`, `full_init_false.qnt`, `full_no_init.qnt`,
`full_violation.qnt` and `full_witness_initonly.qnt` are `full`-mode
pipeline fixtures, parsed live and carrying no recorded IR.

`declared_observation_unbounded.qnt` (0.34 only, parsed live, no recorded IR)
is the init-layer QNT501 probe: its unbounded declared `observation` makes
quint's init auto-check refuse with QNT501.

`co_observation_mixed.qnt` (0.34 only, parsed live, no recorded IR) is the
mixed-observation probe: one unbounded and one bounded declared observation.
The bounded drive is refused by the sibling's auto-check, so the bounded
declaration takes no skip row and the run keeps its failure.

`gated_param_probe.qnt`, `qp001_new_kinds.qnt` and `ql006_param_inv.qnt` are
the 0.34 new-definition fixtures (`invariant`, `observation`, `run`): their
recorded IR and maps are Quint 0.34.0 parses (`quint-0.34 parse`, same
command shape), because the parameterised gated shapes are QNT200-rejected by
the typechecker and exist only in the parse IR. The other fixtures stay
recorded from 0.33.1. Fixture provenance is per fixture, not per
repository.

`full_auto_inv_no_witness.qnt` and `full_auto_inv_observed.qnt` are
`full`-mode pipeline fixtures for the QL010 auto-check attribution
(unconditional on witness candidates, one verdict row per declaration).
`full_auto_inv_imported_fail.qnt` and `full_auto_inv_imported_ok.qnt` carry
the program-scope attribution: an imported invariant that fails names its
declaring module, and an imported-only invariant the auto-check passed is a
pass naming it, not the not-evaluated note. All four are parsed live and
carry no recorded IR.

`supplied_inv_imported_fail.qnt` is a `full`-mode fixture for the supplied
`--invariant` program scope: a supplied name declared in
an imported module resolves over the audited unit and is evaluated and
reported, never the module-local exit 2. The declaration is a nullary `val`
so the cell runs under both quint pins. Parsed live, no recorded IR.

`supplied_inv_imported_ok.qnt`, `supplied_inv_val_ok.qnt`,
`supplied_inv_qualified.qnt` and `qualified_inv_only.qnt` pin the audited
unit's invariant set across all three consumers: the entry module plus its
unqualified imports. `supplied_inv_imported_ok.qnt` (a nullary `invariant`,
0.34 only) and `supplied_inv_val_ok.qnt` (a nullary `val`, both pins) show a
supplied name on an imported-only pass. The row names what was evaluated.
`supplied_inv_qualified.qnt` reaches its declarations only through qualified
imports, so a supplied name for them is refused. `qualified_inv_only.qnt`
(0.34 only) takes the not-evaluated note. All four are parsed live and carry
no recorded IR.

`supplied_lib_no_init.qnt` (0.34 only) and `supplied_lib_no_init_val.qnt`
pin the hostability rule. A library module with no `init` action cannot drive
a name, so resolution skips it. The entry module still reports the violation.

`supplied_shadow_hostability.qnt` (0.34 only) gives the entry and a drivable
sibling the same name, so the entry's own declaration stays the subject.
`supplied_no_init_anywhere.qnt` has no `init` in any module, so a supplied
name is the contracted usage error. `supplied_qualified_hostable.qnt`
declares its only candidate in a drivable module reached through a qualified
import. The entry still refuses the name. `shadow_attrib_pass.qnt` (0.34
only) pins the pass row's attribution to the imported module, never an
unrelated same-named one. `local_pass_only.qnt` and `local_mixed_pass.qnt`
(0.34 only) pin the plain pass for a passing set that contains a local
declaration.

`unit_init_lib.qnt` with `unit_init_entry.qnt`, the `unit_two_hop_*` chain,
`unit_qual_init_lib.qnt` with `unit_qual_init_entry.qnt` and
`unit_shadow_local.qnt` pin unit-level hostability. `unit_init_entry.qnt`
imports its `init` action and the supplied name from a sibling file. The
unit therefore drives a run and evaluates the name. The two-hop chain is
not drivable, because quint does not re-export an import. The entry takes the
init-not-established row. The middle module is one hop from the leaf and
evaluates the name.

`unit_qual_init_entry.qnt` reaches its `init` only through a qualified
import. It has no run to drive.

`unit_shadow_local.qnt` gives the entry a local `init` and a local supplied
name. A sibling's unit carries a same-named declaration through its own
import. The entry's local declaration stays the subject. The pipeline parses
all eight live under both pins. None carries a recorded IR.

`instance_wild_supplied.qnt` and `instance_wild_init.qnt` pin the second
unqualified import form: `import M(c = 1).*` brings the library's names into
the entry without a prefix, so the library joins the audited unit.
`instance_wild_supplied.qnt` drives a supplied name from the entry's own
`init` and reports its violation with the declaring module.
`instance_wild_init.qnt` takes its `init` from the instance import, so the
unit is hostable and the supplied name is evaluated. Both carry a nullary
`val`, so the cells run under both pins. `instance_wild_inv_auto.qnt` (0.34
only) declares the unit's only `invariant` in the instance-imported module,
so the auto-check pass row names it. `import_alias_excluded.qnt` carries the
exclusion side: an aliased import and an aliased instance import reach their
declarations only through the alias prefix, so a supplied name they declare
is refused.

`note_val_only_unit.qnt` declares two nullary `val` declarations and no
`invariant`, so the auto-check census is empty and QL010 takes the census
not-evaluated row; a supplied name evaluates a `val` as a separate reading.
`note_parseonly_sibling.qnt` (0.34 only) puts a parameterised `invariant`,
which quint's typecheck rejects, in an unimported sibling module. The
declaration is outside the audited unit and stops the entry's init run
anyway, so QL010 takes the run row with QL007 carrying the typecheck error.
All six are parsed live and carry no recorded IR.

The export fixtures (parsed live, no recorded IR) pin the third
unqualified route: a re-export.
`export_wild_supplied.qnt` reaches a false supplied name through
`export ExportWildLib.*` in the intermediate module, so the report names the
declaring module and exits 1. `export_init_hosted.qnt` takes both its `init`
and its supplied name through the re-export, so the unit is hostable and the
name is named. `export_inv_auto.qnt` (0.34 only) declares the unit's only
`invariant` behind the re-export, so the auto-check pass row names the
declaring module. `export_chain3.qnt` re-exports a re-export: quint resolves
the leaf's names at the entry, so the unit follows the chain.
`export_alias_qualified.qnt` writes the export against a qualified alias
(`import Lib as Q`), which quint resolves to the aliased module, so the name
is named too. `export_alias_shadow.qnt` puts a top-level module named `Q`
next to the alias `Q`; quint resolves the alias, so the unit follows it and
the supplied name is named from the library, never from the top-level module.
`export_alias_shadow_nonexport.qnt` is the same collision without a
re-export: quint resolves nothing at the entry, so neither module joins the
unit. The named form is name-granular: `export_named_subset.qnt` re-exports
two names from a library that also declares `cap`, so `okname` joins the unit
and `cap` does not, and a supplied `cap` is the usage error rather than a run
quint refuses. `export_named_resolvable.qnt` is the control where the export
names the library's only evaluable declaration. `export_wild_indirect.qnt`
puts a wildcard re-export one hop above a named one: the wildcard provides
only the names the named hop provides, so the leaf's `cap` stays outside the
unit.

`interior_line_tie.qnt` (0.34 only, parsed live, no recorded IR) pins the
span-interior tie at the drive layer: the supplied val composes a multi-line
law whose sibling shares the law's end line, the line the quantifier sits
on. The tie reads line and column, so the supplied row survives.

`crossfile_position.qnt` with `crossfile_position_lib.qnt` (0.34 only,
parsed live, no recorded IR) pins the cross-file position check: the lib's
unbounded law refuses the supplied drive, and its quantifier's line and
column coincide with the entry's supplied val span, while a second
referenced val sits two lines down. The location binds only within the
refusal's file, so the cross-file spans stay out of the match and the row
survives; a file-blind or start-blind tie would double-match and fail the
row closed. Both are parsed live and carry no recorded IR.

`shadow_own_leaf.qnt`, `shadow_own_mid.qnt` and
`shadow_own_entry.qnt` pin the shadowing resolution: the supplied
invariant lives in an imported module, and the entry declares a bounded
`lawBody` of the same name as the leaf's unbounded law. The imported
declaration resolves through its own provenance before the audited unit's
scope, so the supplied skip row survives on QL010 and QL011.
`shadow_sib_leaf.qnt`, `shadow_sib_leaf_b.qnt`,
`shadow_sib_mid.qnt` and `shadow_sib_entry.qnt` pin the
sibling-import shadow. Both chains are parsed live and carry no recorded IR.

`int_second_unbounded.qnt` (0.34 only, parsed live, no recorded IR)
pins the Int unbounded quantifier at the observation layer: the second
unbounded observation's own body carries the Int quantifier, so its drive
takes the named skip row through the accounting fallback even though the
first observation's Nat refusal refuses every drive.

`init_multiline_observation.qnt`, `init_annotated_observation.qnt`,
`init_shared_line_observation.qnt` and `init_imported_multiline.qnt` (0.34 only,
parsed live, no recorded IR) pin the shape-independent init-layer tie: the
declared observation is the one unit observation span that contains the
QNT501 refusal location. A multi-line body, a type annotation, a shared
source line and an imported declaration all take the named init skip row.

`obs_alias_second.qnt` and `obs_param_second.qnt` (0.34 only, parsed
live, no recorded IR) pin the provenance-following accounting scan: the
second observation's infinite domain arrives through a pure val alias or a
parameterised pure def, so both observations take their own skip row.

`overlap_two_span.qnt` and `overlap_vals_two_span.qnt` (0.34 only, parsed live,
no recorded IR) pin the two-span tie: a multi-line law's leaked end column
puts the QNT501 refusal inside both law and cap extents, so the tie is
ambiguous and fails closed on the supplied invariant and the accounting
fallback.


## Remaining fixture index

Each entry below names the fixture, the class it pins and the behaviour it records.

- `accounting_noswap_control.qnt` (QL004, QL010 and QL011 skip-row accounting): the same helper called with concrete arguments and no swap keeps its accounting row.
- `accounting_swap_chain.qnt` (QL004, QL010 and QL011 skip-row accounting): the accounting scan resolves a mutually swapped parameter chain and awards the observation's row.
- `accounting_true_cycle.qnt` (QL004, QL010 and QL011 skip-row accounting): a true parameter cycle carries no unboundedness verdict, and the observation takes no accounting row.
- `crossfile_tie_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): a bounded local declaration matches the imported observation's refusal line, and the refusal keeps its own file.
- `crossfile_tie_invariant_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): a bounded local val matches the imported observation's refusal line, and the refusal keeps its own file.
- `crossfile_tie_lib.qnt` (QL004, QL010 and QL011 skip-row accounting): an unbounded observation whose refusal line matches the entry declarations' line.
- `full_invariant_nonboolean.qnt` (QL010 run error): a supplied `val` of non-boolean type: quint answers QNT500, and the audit reports a run error.
- `full_invariant_puredef.qnt` (QL010 supplied-name usage error): a supplied name that is a `pure def`: the usage error names the declaration and its shape.
- `full_invariant_pureval.qnt` (QL010 supplied-name usage error): a supplied name that is a `pure val`: the usage error names the declaration and its shape.
- `full_observation_error.qnt` (QL004 run error): an observation that raises a runtime error (QNT503): the run fails as analysis-incomplete and records no skip row.
- `full_observation_violated.qnt` (QL004 skip row): one unbounded observation takes its skip row while a bounded unreachable observation still fails QL004.
- `full_unbounded_quantifier.qnt` (QL004, QL010 and QL011 skip row): an unbounded `Nat` law: quint refuses the drive with QNT501, and the row is an info finding.
- `full_witness_dead.qnt` (QL004 dead witness): a state-reading witness val that no sampled trace reaches: QL004 reports a fail.
- `helper_chain_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): the supplied val composes the imported helper, which composes the unbounded law in its own module.
- `helper_chain_lib.qnt` (QL004, QL010 and QL011 skip-row accounting): the supplier composes a helper whose own body composes the unbounded law.
- `helper_routed_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): the accounting follows the declaring module of an imported supplied invariant's unbounded law.
- `helper_routed_lib.qnt` (QL004, QL010 and QL011 skip-row accounting): the supplied invariant composes an unbounded law declared in its own module.
- `init_bounded_neighbour.qnt` (QL004, QL010 and QL011 skip-row accounting): the init tie counts unit observation spans only, with a bounded observation beside the unbounded one.
- `init_leak_extent_val.qnt` (QL004, QL010 and QL011 skip-row accounting): a multi-line val whose leaked extent covers the quantifier is not a candidate for the init tie.
- `mixed_import_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): an imported unbounded observation sits beside a bounded local observation, and the bounded one keeps the failure.
- `mixed_import_lib.qnt` (QL004, QL010 and QL011 skip-row accounting): the library declares an unbounded observation imported into an entry that declares a bounded one.
- `mixed_local_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): the entry declares the unbounded observation locally and takes its named row beside an imported bounded sibling.
- `mixed_local_lib.qnt` (QL004, QL010 and QL011 skip-row accounting): the library declares a bounded observation beside an entry that declares an unbounded one.
- `overlap_max_two_span.qnt` (QL004, QL010 and QL011 skip-row accounting): the maximal two-span geometry with the leak inside the cap extent: the tie sees two spans.
- `param_shadow_bounded_val.qnt` (QL004, QL010 and QL011 skip-row accounting): a parameter binding shadows a module-level bounded val of the same name and carries the unbounded argument.
- `ql001_clean.qnt` (QL001): the clean control: `advance` is an `all` composition with a pure-def call and a guard.
- `ql001_pure_call.qnt` (QL001): a call to a pure def as an action body gets no thinness credit.
- `ql001_thin.qnt` (QL001): the thin-action class: `advance` calls a state-reading `def`, and `fallback` carries a no-op fallback branch.
- `ql001_thin_leaf.qnt` (QL001): a leaf action whose body is a bare assignment is thin.
- `ql001_wrapper.qnt` (QL001): a wrapper action that binds a nondet and calls a helper action is credited as composed.
- `ql002_clean.qnt` (QL002): the clean control: the choice is a sum type.
- `ql002_field.qnt` (QL002): a record-field comparison is not a string comparison; only the real string literal is flagged.
- `ql002_field_clean.qnt` (QL002): a record-field comparison produces no QL002 finding.
- `ql002_strings.qnt` (QL002): string literals compared with `==` or assigned into state are flagged.
- `ql003_clean.qnt` (QL003): the clean control: each action assigns only one var.
- `ql003_grouping.qnt` (QL003): two vars always assigned together form one record-grouping candidate.
- `ql006_bool_tautology.qnt` (QL006): a declared `bool` val set to the literal `true` is a tautology over state.
- `ql006_call_refusal.qnt` (QL006): a call in the invariant body is opaque, so QL006 reports an info refusal and evaluates nothing.
- `ql006_chain.qnt` (QL006): a val chain that reaches a state variable has no finding.
- `ql006_chain_clean.qnt` (QL006): a val chain over a bounded expression has no finding.
- `ql006_clean.qnt` (QL006): a state variable read in a bounded range is a real property.
- `ql006_corpus_shapes.qnt` (QL006): an int-typed constant and a bounded `and` proposition from a real spec: the constant is not a proposition.
- `ql006_invariants.qnt` (QL006): a literal `true` fails, a const-only premise warns and a state read is a real property.
- `ql006_opaque_control.qnt` (QL006): a state path through an opaque def warns as an unanalysed dependency and never claims const-only.
- `ql006_opaque_def.qnt` (QL006): a non-proposition chain through an opaque def stays silent.
- `ql006_param_seed.qnt` (QL006): a parameter that shares a module var's name shadows it, so the body reads no state and is a tautology.
- `ql006_param_subjects.qnt` (QL006): parameterised `val` and `temporal` are subjects; the plain bounded val is a real property.
- `ql006_pure_chain.qnt` (QL006): a `pure val` reading state feeds a dependent val, which keeps its literal-bound warn.
- `ql006_pure_param_bound.qnt` (QL006): a parameterised `pure def` is a subject; the unused constant body is a bound warn.
- `ql006_pure_tautology.qnt` (QL006): a literal `true` in a `pure val` and a nullary `pure def` is a tautology.
- `ql006_subject_constants.qnt` (QL006): an untyped literal set, a set constant and typed string constants are not propositions and stay silent.
- `ql006_subject_propositions.qnt` (QL006): a declared `bool`, an equality proposition and a `not(false)` are genuine tautologies.
- `ql008_clean.qnt` (QL008): the clean control: every leaf action assigns both vars.
- `ql008_helper_all.qnt` (QL008): a helper action that assigns all vars is credited through the call.
- `ql008_helper_chain.qnt` (QL008): a three-action call chain to a complete leaf is credited.
- `ql008_helper_cycle.qnt` (QL008): a call cycle among helper actions yields one info finding and claims no census.
- `ql008_helper_partial.qnt` (QL008): a helper that assigns only one var leaves the wrapper and the helper incomplete.
- `ql008_pure_def.qnt` (QL008): a pure def as an action body contributes no credit, and both vars warn.
- `ql008_stutter.qnt` (QL008): a leaf action that omits one var gets the omitted-var warn and the stutter suggestion.
- `ql008_vars.qnt` (QL008): a leaf action that assigns one of two vars warns.
- `ql009_clean.qnt` (QL009): the clean control: every action is reachable from `step`.
- `ql009_cycle.qnt` (QL009): the recorded IR carries a two-action call cycle reachable from `step`, and the check is clean.
- `ql009_helper_reach.qnt` (QL009): reachability follows calls to a helper action, so `cleanup` is reached through `housekeeping`.
- `ql009_let_step.qnt` (QL009): a `nondet` prefix decodes as a let, and the `any` composition sits under the binder, so the step shape holds.
- `ql009_missing.qnt` (QL009): a module with no `step` action warns.
- `ql009_orphan.qnt` (QL009): an action that is not reachable from `step` warns.
- `ql009_step.qnt` (QL009): a `step` that calls one of two actions leaves the other action orphaned.
- `qp001_clean.qnt` (QP001): the clean control: a bounded state property is not void.
- `qp001_literal_false.qnt` (QP001): a contradiction and a tautology are void properties: one constant-false and one constant-true fail.
- `qp002_clean.qnt` (QP002): the clean control: a pure def parameter use reads no state.
- `qp002_genuine_read.qnt` (QP002): a `pure def` whose body reads a state variable fails.
- `qp002_let_shadow.qnt` (QP002): a `let` binder of the same name shadows the state variable, so no finding lands.
- `qp002_param_renamed.qnt` (QP002): a renamed parameter reads no state, so no finding lands.
- `qp002_param_shadow.qnt` (QP002): a parameter of the same name as the state variable shadows it, so no finding lands.
- `qp002_puredef.qnt` (QP002): a nullary `pure def` reading state fails, and the parameterised sibling is clean.
- `qp002_pureval.qnt` (QP002): a `pure val` reading state fails, and a constant sibling is clean.
- `qp002_pureval_clean.qnt` (QP002): a `pure val` with a constant expression is clean.
- `qp003_fwd.qnt` (QP003): a forward reference inside one module: the parser toposorts it, so QP003 is not emitted.
- `qualified_ref_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): the supplied invariant composes a qualified reference to the library's unbounded law.
- `qualified_ref_lib.qnt` (QL004, QL010 and QL011 skip-row accounting): the library declares the unbounded law reached through a qualified import reference.
- `quantifier_multiline.qnt` (QL004, QL010 and QL011 skip-row accounting): the quantifier interior spans several lines.
- `quantifier_nested.qnt` (QL004, QL010 and QL011 skip-row accounting): a finite outer quantifier wraps an unbounded Nat quantifier.
- `quantifier_pages.qnt` (QL004, QL010 and QL011 skip-row accounting): the quantifier interior spans eighty source lines.
- `sameline_init_observation.qnt` (QL004, QL010 and QL011 skip-row accounting): the bounded observation shares one source line with the unbounded sibling and is not a witness candidate.
- `sameline_observation.qnt` (QL004, QL010 and QL011 skip-row accounting): a bounded and an unbounded observation share one source line; the bounded one takes no skip row.
- `sameline_order_observation.qnt` (QL004, QL010 and QL011 skip-row accounting): the unbounded observation comes first; the bounded sibling still takes no skip row.
- `shared_import_auto_fail.qnt` (QL010 deduplication): two audited modules import the same false invariant: both QL010 rows fail, and the flat list keeps one row.
- `shared_import_fail.qnt` (QL010 deduplication): two audited modules import the same failing declaration: both QL010 rows fail, and dedup collapses the identical rows.
- `shared_import_one_fail.qnt` (QL010 deduplication): two audited modules import different libraries and only one fails: the per-unit verdicts are pass and fail.
- `span_end_boundary.qnt` (QL004, QL010 and QL011 skip-row accounting): the quantifier sits on a multi-line body span's last line; the inclusive tie accepts the refusal.
- `span_start_boundary.qnt` (QL004, QL010 and QL011 skip-row accounting): the quantifier starts at the body span's first position, and the inclusive tie accepts the refusal.
- `supplied_entry_val_init.qnt` (QL010 supplied-name hostability): a nullary `val init` in the entry: no module has an `init` action, so the supplied name is refused.
- `supplied_lib_val_init.qnt` (QL010 supplied-name hostability): a library declares a nullary `val init`: hostability requires an `init` action, so resolution skips it and the entry runs.
- `supplied_sibling_lacks.qnt` (QL010 supplied-name hostability): a drivable sibling whose unit lacks the supplied name does not veto the module that hosts it.
- `supplied_sibling_nowhere.qnt` (QL010 supplied-name hostability): a supplied name that resolves in no module is the usage error.
- `supplied_two_declaring.qnt` (QL010 supplied-name hostability): a supplied name declared in two drivable units: each unit evaluates its own declaration; a local pass reports no row.
- `threehop_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): the entry imports the declaring module only.
- `threehop_leaf.qnt` (QL004, QL010 and QL011 skip-row accounting): the provenance leaf sits three import hops from the supplied invariant's module.
- `threehop_low.qnt` (QL004, QL010 and QL011 skip-row accounting): the second provenance hop imports the leaf unqualified and re-exports it.
- `threehop_mid.qnt` (QL004, QL010 and QL011 skip-row accounting): the first provenance hop imports the low module unqualified and re-exports it.
- `threehop_top.qnt` (QL004, QL010 and QL011 skip-row accounting): the declaring module composes the leaf law three import hops away.
- `tie_resolves_one_span.qnt` (QL004, QL010 and QL011 skip-row accounting): the tie count reaches one closure span when a geometrically overlapping neighbour stands outside the closure.
- `two_unbounded_observations.qnt` (QL004, QL010 and QL011 skip-row accounting): two unbounded observations in one module each take their own named skip row.
- `twohop_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): the entry imports the middle module only, so the leaf law is two import hops away.
- `twohop_leaf.qnt` (QL004, QL010 and QL011 skip-row accounting): the leaf declares the unbounded law that the supplied invariant reaches across two import hops.
- `twohop_mid.qnt` (QL004, QL010 and QL011 skip-row accounting): the middle module's supplied invariant composes the law its unqualified import provides.
- `unit_scope_entry.qnt` (QL004, QL010 and QL011 skip-row accounting): the entry's own supplied val composes the unqualified imported unbounded law, and the unit-scope fallback resolves it.
- `unit_scope_lib.qnt` (QL004, QL010 and QL011 skip-row accounting): the library declares the unbounded law that the entry's own supplied val imports unqualified.
- `unit_two_hop_entry.qnt` (QL010 hostability): two hops from the leaf's `init`: quint does not re-export an import, so the unit is not drivable.
- `unit_two_hop_leaf.qnt` (QL010 hostability): the `init` action sits here, two import hops from the entry.
- `unit_two_hop_mid.qnt` (QL010 hostability): one hop from the leaf's `init`, so its unit is drivable.
- `val_after_veto.qnt` (QL004, QL010 and QL011 skip-row accounting): a witness val declared after the unbounded observation cannot reach it, so the drive keeps its failure.
