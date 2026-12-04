# Erdős Problem 23 in Lean 4

Erdős asked whether every triangle-free graph on $5n$ vertices can be made bipartite by deleting at most $n^2$ edges. Equivalently, a cut must leave at most $n^2$ of the graph’s $e$ edges on the same side.

## Verified reduction

All eight Lean 4.33.1 modules built with zero warnings and zero `sorry` placeholders. Their proofs use only `propext`, `Classical.choice`, and `Quot.sound`. With cached dependencies and one compiler process at a time, `lake build --wfail` used about 1.82 GB of peak resident memory.

- `OMAReductions/` contains the common steps of the four-leaf reduction and Attempt 4’s lower-density branch. A surviving counterexample in that branch must satisfy $e > 2.215n^2$. The open-math-agents source workspace combines both branches in `scratch/erdos23-full-composed.lean`.
- `Erdos23/erdos23-3col-balanced-master.lean` proves that every Leaf 3 counterexample with three equal color classes satisfies `BalancedLeaf3OpenResidual`.
- `Erdos23/erdos23-leaf3-subcase.lean` proves the target for $3.1075n^2 \le e \le 3.99625n^2$ when the graph has an independent set of size at least $2.95n$ or a homomorphism to the Clebsch, Petersen, Grötzsch, or Wagner graph.
- `Erdos23/erdos23-edge-block-cover.lean` proves $e \ge 4n^2+4$ under the Leaf 3 block hypothesis when two pairs of disjoint induced bipartite blocks together cover all edges. This excludes the 14-vertex `r4` template.

## Reusable tools

The Python tools use only the standard library. In `tools/`, `leaf3_cs_sdp_solver.py` solves flag-algebra semidefinite programs numerically, and `leaf3_cs_sos_lib.py` constructs five-vertex moment matrices with exact `Fraction` coefficients. The companion driver for exact rational $LDL^{\mathsf T}$ dual certification is in the source workspace at `scratch/leaf3_cs_sos_run.py`.

`leaf3_disjoint_exact.c` uses integer branch-and-bound to find two disjoint induced bipartite blocks exceeding a supplied edge cap or certify the cap by exhaustion. `leaf3_cs_benchmarks.py` uses `leaf3_3col_lib.py` to replay the shared-neighbor, alternating-stress, and flow-residual JSON results, including 7,013 alternating-stress records.

## Open frontier

Balanced three-color Leaf 3 remains open in the middle-density regime $3n^2+2 < e < 4n^2$. Local cuts, moment smoothing, and six-vertex linear programs still give bounds above the $n^2$ deletion target.

## Quickstart

From the repository root, with Elan and Python 3 installed, build the Lean library and run both Python self-tests.

```sh
lake exe cache get && lake build --wfail
python3 -B tools/leaf3_cs_sdp_solver.py
python3 -B tools/leaf3_cs_sos_lib.py
```

## License

The MIT license covers original contributions to this export. Upstream code and formal statements retain their Apache-2.0 terms and attribution to Guillaume Baud, the Left to Solve contributors, and The Formal Conjectures Authors. [MIT license](LICENSE) · [Upstream notice](https://github.com/adsor27/open-math-agents/blob/9be9e9e5f67f087d9a859352607443da6c74193c/NOTICE) · [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0)
