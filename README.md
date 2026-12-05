# Local Measures of Interval Edge-Uncolorability (arXiv:2609.15873)

Lean 4 (`leanprover/lean4:v4.35.0-rc2`, Mathlib) formalization disproving the weak-local-deficiency
case of Problem 6.6, resolving Problem 6.1, and establishing exact deficiency formulas and extremal
constructions for Problems 6.2, 6.3, and 6.4 of Carl Johan Casselgren and Petros A. Petrosyan,
*Local measures of interval edge-uncolorability*, [arXiv:2609.15873](https://arxiv.org/abs/2609.15873).

## Main Results

Inside the `Arxiv260915873` namespace, `deficiency`, `localDef`, and `weakLocalDef` formalize the
global deficiency, local deficiency, and weak local deficiency of simple graphs under proper integer
edge colorings.

- **Problem 6.6 (disproved for weak local deficiency):** `weakLocalDef_completeMultipartite_le_one`,
  `problem_6_6_no_completeMultipartite_weakLocalDef_two`, and
  `completeMultipartite_weakLocalDef_dichotomy` prove that every finite complete multipartite graph
  has weak local deficiency in `{0, 1}` (so none has weak local deficiency `2`), and
  `completeMultipartite_localDef_le_one_families` proves `localDef <= 1` for balanced `K_{a,...,a}`,
  split-complete `K_{m,1,...,1}`, and three-part `K_{a,b,1}` graphs.
- **Problem 6.1 (linear growth order):** `pinsker_bipartite_expander_apex`,
  `problem_6_1_max_deficiency_by_maxDegree`, and `problem_6_1_max_deficiency_by_order` prove that
  the maximum local and weak local deficiencies of graphs (and of connected bipartite graphs) grow
  as `Theta(Delta)` and `Theta(|V|)` (with self-contained Vizing and Konig upper bounds in
  `vizing_localDef_upper_bounds` and `konig_bipartite_localDef_upper_bounds`);
  `projectivePlane_apex_localDef_lower_bound` and `projectivePlane_apex_primePower` yield connected
  bipartite graphs with `localDef >= ceil((q^2 - 2q - 2) / 3)` and `Delta = q^2 + q + 1`; and
  `generalizedHertz_weakLocalDef_lower_bound`, `tree_leafCount_extremal_barrier`, and
  `balancedTernaryTree_sharp_barrier` characterize the logarithmic barrier for tree-apex graphs.
- **Problems 6.2, 6.3, and 6.4:** `malafiejski_exact_deficiency_triple`,
  `hertz_exact_deficiency_and_localDef`, `hertz_twoFan_exact_weakLocalDef`, and
  `problem_6_2_strict_triple_realizations` evaluate exact triples `(deficiency, localDef,
  weakLocalDef)` on Malafiejski rosettes, Hertz graphs, and infinite regimes of strict triples
  `k > l > m >= 1`; `problem_6_3_subdividedBicliqueApex` and `problem_6_3_tutteCoxeterPartialApex`
  construct connected graphs with `weakLocalDef >= 2` at `(Delta, |V|) = (30, 42)` (bipartite) and
  `(28, 31)`; and `problem_6_4_linear_extremal_bounds` gives matching `Theta(k)` extremal bounds.

## Repository Layout

- `Arxiv260915873.lean`: self-contained definitions and proofs (`0` `sorry`, standard axioms
  `propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` and `Solution.lean`: standalone statement module and solution import checked by
  `comparator.json` and `scripts/verify-comparator.sh`.
- `paper/arxiv_2609_15873.tex` and `paper/arxiv_2609_15873.pdf`: mathematical exposition and
  declaration map.
- `formalization.yaml`: Palomar `v0.4` metadata.

## Verification

```sh
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
