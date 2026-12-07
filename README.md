# Erdős Problem #23 in Lean 4 (`TCB-0` Formal Reduction & Balanced 3-Color Framework)

**Erdős Problem #23** (also known as Erdős's max-cut conjecture for triangle-free graphs) asks whether every triangle-free graph $G$ on $N = 5n$ vertices can be made bipartite by deleting at most $n^2 = N^2/25$ edges (`Erdos23.Statements.general`).

This repository provides a **self-contained, TCB-0 Lean 4.33.1 formalization** anchored at the single entry point [`Erdos23/Interface.lean`](Erdos23/Interface.lean). Every headline theorem builds cleanly under `lake build --wfail` with **zero `sorry`**, **zero `native_decide`**, and axioms restricted strictly to `[propext, Classical.choice, Quot.sound]`. Exploratory Python/C/JSON research scripts are strictly separated inside [`diagnostics/`](diagnostics/) with an explicit non-certifying notice ([`diagnostics/README.md`](diagnostics/README.md)).

## Verified Quickstart (`TCB-0`)

With Lean `v4.33.1` (`elan`) installed and Mathlib cached:

```sh
lake exe cache get
lake build --wfail Erdos23.Interface
lake build --wfail
python3 scripts/check_axioms.py          # enforce axiom allowlist & source hygiene
python3 scripts/check_axioms.py --clean  # full clean rebuild of all 10 project modules
python3 scripts/check_axioms.py --log AXIOM_AUDIT.txt  # verify archived transcript
```

Building `Erdos23.Interface` verifies all ten Lean 4 modules together and runs `#print axioms` on all 18 exported headline theorems (plus both internal `HalfCut` closures). The standalone Python 3 (stdlib-only) gate [`scripts/check_axioms.py`](scripts/check_axioms.py) enforces that all 20 `#print axioms` outputs in `Erdos23/Interface.lean` and all 14 internal module `#print axioms` outputs depend strictly on `{propext, Classical.choice, Quot.sound}`—exiting non-zero if any non-allowlisted axiom appears or any expected declaration is missing—and scans `Erdos23/` and `OMAReductions/` for `sorry`, `admit`, `axiom`, and `native_decide`.

### Reproducibility Snapshot

- **Toolchain (`lean-toolchain`):** `leanprover/lean4:v4.33.1`
- **`lake-manifest.json` SHA-256:** `155d310474e19d65302161a4ccd2a126454e1581ccd676529a6a9ff204651f44`
- **Project Lean source-tree SHA-256 (`Erdos23/` + `OMAReductions/`, 10 files, 11,025 lines):** `7f09d51a5df769c4da8953b497ff6d62b6dfa1714b666e92510c10ffb842323e` (computed via `LC_ALL=C find Erdos23 OMAReductions -name '*.lean' | LC_ALL=C sort | xargs sha256sum | sha256sum`; Lean tree unchanged since commit `b6e1c8103c29e51b619fca33aca7073555ebda0f`)
- **Cache policy:** Clean rebuild of all 10 project modules (`rm -rf .lake/build/lib/lean/Erdos23 .lake/build/lib/lean/OMAReductions` followed by `lake build --wfail Erdos23.Interface`) with cached Mathlib (`lake exe cache get`); [`AXIOM_AUDIT.txt`](AXIOM_AUDIT.txt) archives the raw compiler transcript (`Built` rather than `Replayed` across all 10 modules) together with the `scripts/check_axioms.py` pass output. With cached Mathlib dependencies and single-core compilation, peak resident memory stays around ~1.8 GB.

## Repository Structure & Module Provenance

### Formal Lean 4 Development (`TCB-0`: `Erdos23/` + `OMAReductions/`)

- [`Erdos23/Statements.lean`](Erdos23/Statements.lean) *(Upstream — Formal Conjectures)*: Canonical statement `Prop` abbreviations (`Erdos23.Statements.general`, `orderFive`, `orderTwentyFive`, `orderTwentyFiveTight`, `blowupC5Tight`) and graph definition `blowupC5` (none are proved theorems) extracted from `FormalConjectures/ErdosProblems/23.lean` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- [`OMAReductions/R_Erdos23_erdos_23_R2.lean`](OMAReductions/R_Erdos23_erdos_23_R2.lean) *(Upstream adaptation — `open-math-agents`)*: Proves the Erdős–Faudree–Pach–Spencer (1988) dense bound ($e \ge 5n^2$) on arbitrary input graphs, branches explicitly at $e \le 2n^2$ via an abstract half-cut parameter `H2` (proved by `HalfCut.sol_r2` in `Erdos23/Interface.lean`, giving at most $\lfloor e/2 \rfloor$ deletions and thus also closing $e = 2n^2 + 1$ on arbitrary inputs), and reduces arbitrary inputs in `Erdos23.Statements.general` via maximal triangle-free extension $K \supseteq G$ (which preserves failure of the deletion bound, but may increase edge count and need not preserve a balanced 3-coloring) to $2n^2 \le e < 5n^2$ maximal triangle-free graphs (`H1`).
- [`OMAReductions/R_Erdos23_erdos_23_R2_H1_R1.lean`](OMAReductions/R_Erdos23_erdos_23_R2_H1_R1.lean) *(New)*: Two-neighborhood bipartite extension cut identity (`extend_cut`).
- [`OMAReductions/R_Erdos23_erdos_23_R2_H1_R1_H1_R1.lean`](OMAReductions/R_Erdos23_erdos_23_R2_H1_R1_H1_R1.lean) *(New)*: Post-maximalization Blakley–Roy $P_3$ inequality raising the lower density bound on maximal graphs to $\frac{271}{125}n^2 = 2.168n^2$, subset Mantel $\alpha(G) < 3n$, $\{C_3,C_5\}$-free and $C_5$-homomorphism elimination, greedy bipartite extension, 3-colorable cut up to $e \le 3n^2+2$, and split at $3n^2+2$.
- [`OMAReductions/R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1.lean`](OMAReductions/R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1.lean) *(New)*: Post-maximalization lower-middle branch raising the lower edge threshold on maximal graphs to $\frac{443}{200}n^2 = 2.215n^2$, proving $n \ge 2$, and splitting at $5n^2/2$ into the universal cut-existence propositions **Leaf 1** and **Leaf 2** ($\chi \ge 4$, neither taking a `no-cut` hypothesis).
- [`OMAReductions/R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1.lean`](OMAReductions/R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1.lean) *(New)*: Post-maximalization upper-middle branch proving Chen–Jin–Koh ($\delta > 3N/8 \implies C_5$-homomorphism), diameter $\le 2$ from maximality, disjoint bipartite block packing ($2n^2 + 1 + |E[W_1]| + |E[W_2]| < e$), and splitting at $4n^2$ into the universal cut-existence propositions **Leaf 3** ($3n^2+2 < e < 4n^2$) and **Leaf 4** ($4n^2 \le e < 5n^2$, neither taking a `no-cut` hypothesis).
- [`Erdos23/erdos23-3col-balanced-master.lean`](Erdos23/erdos23-3col-balanced-master.lean) *(New)*: Post-maximalization balanced (equal-class) 3-colorable Leaf-3 framework (`6,278` lines), proving that any balanced 3-colorable Leaf-3 counterexample satisfies every one of the 13 conjuncts of `BalancedLeaf3OpenResidual` (which are not all mutually independent) and formulating `BalancedLeaf3NoResidual` as a sufficient condition (without assuming `no-cut`).
- [`Erdos23/erdos23-leaf3-subcase.lean`](Erdos23/erdos23-leaf3-subcase.lean) *(New)*: Standalone finite-graph cut theorems: unconditional cut bound `indep_cut_295` ($\alpha(G) \ge 2.95n$) plus Clebsch ($Cl_{16}$), Petersen ($P_{10}$), Grötzsch ($G_{11}$), and Wagner ($M_8$) 5-cut homomorphism theorems packaged over $[3.1075n^2, 3.99625n^2]$ (which lies strictly inside Leaf 3's $(3n^2+2, 4n^2)$ range for $n \ge 5$), with `petersen_embeds_clebsch` and `grotzsch_embeds_clebsch` proved as adjacency-preserving homomorphisms into $Cl_{16}$ (so homomorphisms into $P_{10}$ or $G_{11}$ compose into $Cl_{16}$, while Wagner's $M_8$ 5-cut certificate likewise induces a $Cl_{16}$ homomorphism and is retained as an explicit convenience wrapper).
- [`Erdos23/erdos23-edge-block-cover.lean`](Erdos23/erdos23-edge-block-cover.lean) *(New)*: Conditional exclusion (`density_of_block_cover`, `density_of_r4_template`) showing that two pairs of disjoint induced bipartite blocks covering all edges force $e \ge 4n^2+4$ under Leaf 3's block cap, excluding the 14-vertex `r4` template.
- [`Erdos23/Interface.lean`](Erdos23/Interface.lean) *(New — Single Canonical Entry Point)*: Self-contained elementary max-cut proofs (`HalfCut.sol_r2`, `HalfCut.sol_r2_h1_r1`), complete four-leaf composition (`erdos23_of_four_leaves`), full composition with the balanced residual (`erdos23_of_four_leaves_and_balanced_residual`, `erdos23_of_four_leaves_sharpened`), re-exports of all Leaf-3 subcase and block-cover exclusions, and clean-rebuild `#print axioms` transcript recorded in [`AXIOM_AUDIT.txt`](AXIOM_AUDIT.txt) (`Built` across all 10 modules after clearing `.lake/build/lib/lean/{Erdos23,OMAReductions}`, with the Lean tree unchanged since commit `b6e1c8103c29e51b619fca33aca7073555ebda0f`).
- [`scripts/check_axioms.py`](scripts/check_axioms.py) *(New — Enforced Axiom & Hygiene Gate, stdlib only)*: Verifies all 34 `#print axioms` declarations (20 in `Erdos23/Interface.lean` + 14 internal module audits) strictly against `{propext, Classical.choice, Quot.sound}`, scans `Erdos23/` and `OMAReductions/` for `sorry`, `admit`, `axiom`, and `native_decide`, and prints deterministic SHA-256 hashes (`lake-manifest.json` and Lean source tree).

### Non-Certifying Tools (`diagnostics/`)

All Python, C, and JSON files live exclusively in [`diagnostics/`](diagnostics/). They are exploratory tools not relied upon by any formal Lean theorem; see [`diagnostics/README.md`](diagnostics/README.md).

### Manuscript (`paper.tex`, `references.bib`, `paper.pdf`) & Axiom Audit (`AXIOM_AUDIT.txt`)

Full mathematical exposition leading directly with the headline theorems in Section 1, four-leaf reduction and balanced residual dependency diagrams, compact Lean specification appendix for direct specification-parity auditing, reformatted PDF audit appendix (with raw unmodified compiler output, toolchain/SHA-256 hashes, cache policy, and `scripts/check_axioms.py` pass output archived in [`AXIOM_AUDIT.txt`](AXIOM_AUDIT.txt)), explicit upstream/new attribution and scope calibration (post-maximalization vs. arbitrary-input bounds, exact `Leaf1`–`Leaf4` and `BalancedLeaf3NoResidual` semantics), and literature comparison (including Erdős–Faudree–Pach–Spencer 1988, Erdős–Győri–Simonovits 1992, Jin 1995, Chen–Jin–Koh 1997, Naserasr 2007, DeVos–Šámal 2011, Hatami–Hladký–Král'–Norine–Razborov 2013, Šámal 2015, the published Balogh–Clemen–Lidický 2021 proceedings paper, and the unrefereed Ferudun 2026 preprint).

## License

The MIT license ([LICENSE](LICENSE)) covers original contributions in this repository. Upstream code and formal statements retain their Apache-2.0 terms and attribution to Guillaume Baud, the Left to Solve contributors (`open-math-agents`), and The Formal Conjectures Authors (`formal-conjectures`).
