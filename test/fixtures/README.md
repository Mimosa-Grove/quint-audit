# Test fixtures

Synthetic Quint specifications (generated, no real user specs) and the IR and
source map recorded from `quint parse` 0.33.1. Each `specs/<name>.qnt` pairs
with `ir/<name>.json` (parse IR) and `ir/<name>-map.json` (source map).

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

