# xsinv-optimization: Lean 4 proof

Self-contained Lean 4.37.1 proof for the xsinv K32 inversion optimization.
It lives at `proofs/xsinv-optimization` in the repository. There are no
Mathlib or Lake package dependencies: `lean-toolchain` pins
`leanprover/lean4:v4.37.1`, and the circuit, filter and table data are embedded
in the Lean modules (no runtime data paths). Do not commit `.lake/` or `.elan/`;
`proofs/xsinv-optimization/.gitignore` excludes them.

## Headline results

* `XSinV.Opt.K32Results_eq_preimage_KBaseCorrected`
  (`XSinV/Opt/FinalTheorem.lean`):
  `K32Results KBaseCorrected o = Preimage o` for every output `o`.
* `XSinV.Opt.K32Results_VPBaseLiteral_eq_preimage_unconditional`
  (`XSinV/Opt/KLiteralBridge.lean`): the same result-set equality for the
  literal, lane-less VP-table predicate `VPBaseLiteral`.

Both are checked with only Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` — no `sorryAx` and no native
activity axioms. `XSinV/Opt/FinalAxiomAudit.lean` prints and asserts the
closure of all 39 current headline declarations; it fails unless every closure
is exactly those three axioms.

The theorems concern the Lean-defined circuit/filter and literal VP-table
semantics. They do not connect to the C++ sources, AVX-512 intrinsics,
OpenMP, compiler output, or the literal reference-runner control flow. The
beam-search optimization is also outside this Lean development.

## Prerequisites

* Lean 4.37.1 through [elan](https://github.com/leanprover/elan), with `lake`
  available on `PATH`. The repository pins the exact toolchain in
  `lean-toolchain`; elan will fetch it on first use.
* GNU `make` is optional. Without it, run the two `lake` commands below
  directly.

A clean build is fairly heavy: about 8 minutes on a local 8-thread machine,
with a single Lean process peaking around 3.6 GB and the build tree around
8.6 GB. Use a machine with at least 16 GB RAM.

## Run

From `proofs/xsinv-optimization`:

```sh
make                 # defaults to: lake build + axiom audit
make build           # lake build (final theorem + literal bridge)
make audit           # build, then lake env lean XSinV/Opt/FinalAxiomAudit.lean
make clean           # lake clean
```

Equivalent direct commands:

```sh
lake build
lake env lean XSinV/Opt/FinalAxiomAudit.lean
```

The audit prints one `depends on axioms: [...]` block per current headline
declaration and then `axiom audit passed: 39 declarations`. It exits nonzero if
any closure contains anything other than the three standard Lean axioms.

## Snapshot notes

This directory is the build closure of the frozen zero-activity-axiom snapshot
(Lean 4.37.1), trimmed so that `lake build` builds the final theorem and the
literal bridge. Legacy intermediate assemblies, the old native-axiom activity
lemmas (`XSinV/Opt/KActivity.lean` and `XSinV/Opt/KActivity/G*.lean`),
historical axiom audits, the data emitter and its provenance JSON are not
included. Proof statements and proof scripts are unchanged; the only edits to
copied proof modules are import-line removals (six unused legacy imports in
`XSinV/Opt/FinalTheorem.lean`, and the unused `KActivity` barrel import in
`XSinV/Opt/KActivityDischargedKernelZero.lean` and
`XSinV/Opt/KActivityKernel/AssemblyKernelZero.lean`) plus the removal of one
absolute source path from the docstring of `XSinV/Circuit/Data.lean`.
`XSinV/Opt/FinalAxiomAudit.lean` lists only the current final results (with a
self-checking axiom assertion).
