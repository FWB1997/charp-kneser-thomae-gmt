# Summary: Kneser Thresholds, Thomae's Function, and Unconditional Geometric Measure Theory over $\mathbb{F}_p((t))$

This companion note summarizes the mathematical architecture and Tier 1 / Tier 2 verification boundary of `paper/main.tex` (2,137 lines, pure ASCII AMS-LaTeX) and the standalone Lean 4.36.0 library `lean/CharpKneserGMT` (12,681 lines across 6 files, depending strictly on `Mathlib` and `teorth/pfr`).

## 1. Five-Theorem Architecture

1. **Theorem 1.1 (Unconditional Single-Scale $L^2$-Flattening, Tier 1 Lean + Tier 2 prose)**:
   Whenever $\alpha_0 < \alpha_{\mathrm{Kneser}}(\beta, \gamma) := \inf_{D \ge 2} \frac{\lceil \beta D \rceil + \lceil \gamma D \rceil - 1}{D}$, a five-link finitistic engine proves exponential $L^2$-flattening on $R_m = \mathbb{F}_p[t]/(t^m)$ with exponential Frostman slack $\zeta$, uniform over $\alpha \in (0, \alpha_0]$:
   - **Link 1 (`AsymmetricBSGPFR.lean`, `GreedyAndValuationEchelon.lean`)**: Dyadic popular-difference iteration with $\theta$-cancelling coset pullback + directed DRC / 4-step BSG + bounded-torsion PFR (`C_link_torsion p = 3072 p^3 + 15`) + finite Madiman weighted greedy extraction + coset Cauchy-Schwarz.
   - **Link 2 (`GreedyAndValuationEchelon.lean`)**: $\sigma$-shrinking greedy intersection terminating in at most $\lfloor 1/\sigma \rfloor + 1$ steps.
   - **Link 3 (`GreedyAndValuationEchelon.lean`)**: Ultrametric valuation-filtration cardinality, tree-branching Frostman lower bound, and echelon spillover bound.
   - **Link 4 (`FiniteDysonMannBohr.lean`)**: Prefix-preserving two-scale Bohr-set regularity on $\mathbb{Z}/(2m)\mathbb{Z}$ + 5-line maximal-shift additive-error elimination + 10-line exact finite-scale Dyson-Mann-Kneser theorem (`popular_sumset_kneser_mann`).
   - **Assembly (`UnconditionalL2AndBridges.lean`)**: `unconditional_single_scale_energy_sets` and full probability-measure `unconditional_single_scale_L2_flattening`.

2. **Theorem 1.2 (Complete Sharp Borel $ABC$ Dichotomy, Tier 1 thresholds/inclusions + Tier 2 Borel upgrade)**:
   - Closed form $\gamma_{\mathrm{crit}}(\alpha, \beta) = \max(0, \sup_{D \ge 2} \frac{\lfloor \alpha D \rfloor + 1 - \lceil \beta D \rceil}{D})$ (`gammaCrit_eq_closed_form`).
   - Exact measure-zero rational-segment locus $\mathcal{Z}_T$ (`gammaCrit_eq_min_iff_inZT`), global supremum Kaufman/Falconer improvement $1/2$ (`sup_kaufman_falconer_gap_eq_half`), pointwise sharpness across $(0,1)^3$ (`rd_module_sumset_subset`, `sturmian_sumset_subset`), and exponential Sturmian non-concentration against all proper closed subfields and subspaces.

3. **Theorem 1.3 (Unconditional Non-Product Bourgain Projections, Tier 1 identities/collapse + Tier 2 geometry/Borel)**:
   - Single-scale exponential-slack reduction via 3-slope extraction, symmetric Graph BSG + PFR, cross-ratio unit factoring (`three_slope_cross_ratio_identity`), and one-line subgroup homomorphism collapse (`subgroup_hom_sumset_bound`).
   - Governed by Thomae's function $\tau_{\mathrm{Thomae}}(s) = \gamma_{\mathrm{crit}}(s/2, s/2)$ (`gammaCrit_diagonal_rational`, `gammaCrit_diagonal_irrational`), sharp at all rationals via $M_a \times M_a$ over $\mathbb{F}_p[[t^q]]$, and unconditionally full Bourgain at every irrational $s \in (0, 2) \setminus \mathbb{Q}$.

4. **Theorem 1.4 (Unconditional $(s, 2s)$-Furstenberg $\varepsilon$-Improvement, Tier 1 $T_1$ identity + Tier 2 geometry/Borel)**:
   - Automatic $(2s)$-Frostmanity Lemma + explicit $p^{2 r_2}$-bi-Lipschitz projective map $T_1 \in \mathrm{PGL}_3(\mathcal{O}_K)$ (`projective_T1_projection_identity`) with exact $p^{8 r_2}$ fiber tracking into Theorem 1.3(a), proving $\dim_{\mathrm{H}}(E) \ge 2s + \eta(p, s)$ for all $s \in (0, 1/2) \setminus \{1/D : D \ge 3\}$.

5. **Theorem 1.5 (Unconditional Sum-Product and Borel Subring Classification, Tier 1 discrete sum-product + Tier 2 continuous upgrades)**:
   - Quantitative $A + cA$ expansion, exact $\pi_{m-2r}$ valuation-doubling Ruzsa bridge (`discrete_sum_product_to_abc_bridge`), discrete single-scale sum-product (`unconditional_single_scale_sum_product`), upper-box sum-product, and complete Borel subring classification $\dim_{\mathrm{H}}(R) \in \{0, 1\} \cup \{1/D : D \ge 2\}$.

## 2. Live Verification Snapshot

- `python scripts/verify_kneser_thomae_gmt.py`: **8/8 PASS** (K1-K8, 0 random seeds).
- `python scripts/verify_lean_audit.py`: **0 ERRORS** (`lake build CharpKneserGMT` pass; 6 Lean files, **12,681 lines**, 0 forbidden tokens; **53** `#print axioms` strictly in `{propext, Classical.choice, Quot.sound}`; `paper/main.tex` 2,137 lines pure ASCII, 90 labels, 24 bibs, 0 broken refs/cites).
