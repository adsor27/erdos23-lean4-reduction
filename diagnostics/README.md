# Non-Certifying Exploratory & Diagnostic Artifacts

> **Strict TCB-0 Separation Notice:** Every Python script, C solver, and JSON data file in `diagnostics/` is a **non-certifying exploratory / diagnostic research tool**. **No formal theorem or definition in `Erdos23/` or `OMAReductions/` imports, invokes, reads, or depends on anything in this directory.**
>
> All formal claims asserted in `paper.tex` and exported from [`../Erdos23/Interface.lean`](../Erdos23/Interface.lean) are verified exclusively by the Lean 4.33.1 kernel under the standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`zero sorry`, `zero native_decide`).

## Purpose of This Directory

During the development of the Leaf-3 balanced 3-color residual framework (`BalancedLeaf3OpenResidual`) and the disjoint bipartite block-cover exclusions (`Erdos23/erdos23-edge-block-cover.lean`), the tools in this directory were used to:

1. Generate and stress-test small finite templates and weighted blow-up models against subsets of the residual constraints (guiding which stronger families—such as `OptHalfNS`, `ThreshBlk + ReassignC`, `OptSingleNbhd + ReassignC`, and same-color SD moment bounds—needed to be formalized in Lean 4).
2. Experiment numerically and with exact rationals (`fractions.Fraction`) on small flag-algebra semidefinite programs (`k <= 5` patterns) to inspect tightening behavior before attempting formalization.
3. Search finite weighted templates for two disjoint induced bipartite blocks exceeding `2n² + 1` edges (`leaf3_disjoint_exact.c`), which directly inspired the formalized 14-vertex `r4` block-cover theorem (`density_of_r4_template`).

None of these empirical diagnostics or numerical runs are cited as formal proof certificates.

## Inventory

- `leaf3_3col_lib.py` — Pure-Python weighted blow-up evaluator for `3choice`, neighborhood-split (`NS`), `EdgeNS`, `D_sym`, and exact bipartite cut benchmarks.
- `leaf3_cs_benchmarks.py` — Pure-Python `Fraction`/integer replay and summary calculator over saved JSON benchmark records (`closest_eq1`, `alt #6890`, `sphere_mtf #19`, `3317`).
- `leaf3_cs_sdp_solver.py` — Pure-Python primal-dual interior-point semidefinite programming solver for numerical exploration (`--self-test` mode built in).
- `leaf3_cs_sos_lib.py` — Exact rational (`Fraction`) 5-vertex pattern algebra and flag-algebra moment matrix builder for exploratory SOS/SDP analysis.
- `leaf3_disjoint_exact.c` — C integer branch-and-bound searcher for two disjoint induced bipartite blocks on weighted templates.
- `leaf3_alternating_stress_results.json` — Exploratory benchmark records across 7,013 weighted blow-up candidates.
- `leaf3_flow_residual_search_results.json` — Saved exploratory search output for neighborhood-cut residuals.
- `leaf3_shared_neighbor_falsify_results.json` — Saved exploratory search output comparing naive inequality candidates.

## Optional Non-Certifying Self-Tests

```sh
python3 -B diagnostics/leaf3_cs_sdp_solver.py
python3 -B diagnostics/leaf3_cs_sos_lib.py
```

Again, passing or omitting these scripts has zero effect on the Lean 4 kernel verification of `Erdos23.Interface`.
