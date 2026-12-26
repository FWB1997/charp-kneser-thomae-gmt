# Kneser Thresholds, Thomae's Function, and Unconditional Geometric Measure Theory over Positive-Characteristic Local Fields

Standalone pure-mathematics manuscript, deterministic dual-litmus numerical verification suite, and **100% self-contained Lean 4.36.0 formalization** (built strictly on `Mathlib` and `teorth/pfr`, with **zero** external companion libraries, zero `sorry`, zero `native_decide`, and zero custom axioms).

## Main Results over $\mathbb{F}_p((t))$ ($p \ge 2$ prime)

We establish a sharp, unconditional five-theorem theory of projections, $ABC$ sum-products, Furstenberg sets, and Borel subrings over every prime-field positive-characteristic local field $K = \mathbb{F}_p((t))$, with **zero** subfield-avoidance, subspace-avoidance, Ahlfors-regularity, or packing-dimension hypotheses:

1. **Theorem 1.1 (Unconditional Single-Scale $L^2$-Flattening with Exponential Slack)**: Over $R_m = \mathbb{F}_p[t]/(t^m)$, whenever $\alpha_0 < \alpha_{\mathrm{Kneser}}(\beta, \gamma) := \inf_{D \ge 2} \frac{\lceil \beta D \rceil + \lceil \gamma D \rceil - 1}{D}$, there exist $m$-independent constants $\eta, \kappa, \zeta > 0$ such that every triple of probability measures $(\nu_A, \nu_B, \nu_C)$ with exponential Frostman slack $\zeta$ satisfies both the exceptional-set bound $\nu_C(\{u : \|\nu_A * (u \cdot \nu_B)\|_{\ell^2}^2 > p^{-(\alpha+\eta)m}\}) \le p^{-\kappa m}$ and the averaged $L^2$ gain uniformly for all $\alpha \in (0, \alpha_0]$.
2. **Theorem 1.2 (Complete Sharp Borel $ABC$ Dichotomy)**: Exact closed-form critical threshold
   $$\gamma_{\mathrm{crit}}(\alpha, \beta) = \max\!\left(0,\ \sup_{D \ge 2} \frac{\lfloor \alpha D \rfloor + 1 - \lceil \beta D \rceil}{D}\right),$$
   characterization of the measure-zero rational-segment locus $\mathcal{Z}_T$ where $\gamma_{\mathrm{crit}} = \min(\alpha, 1-\beta)$ (strictly beating both Kaufman and Falconer on **100% of 2D Lebesgue measure** of the non-trivial triangle $T = \{0 < \beta \le \alpha < 1\}$, with global supremum improvement $1/2$), complete pointwise sharpness across $(0,1)^3$, and an exponential subfield-avoiding Sturmian barrier in $\beta + \gamma \le \alpha$.
3. **Theorem 1.3 (Unconditional Sharp Non-Product Bourgain Projection Theorem)**: For every Borel set $E \subseteq \mathbb{F}_p((t))^2$ of Hausdorff dimension $s \in (0, 2)$, the exceptional set of orthogonal projections $\pi_c(x, y) = x + cy$ failing $\dim_{\mathrm{H}}(\pi_c(E)) \ge s/2 + \eta$ has dimension bounded by **Thomae's ("popcorn") function**
   $$\tau_{\mathrm{Thomae}}(s) = \begin{cases} 1/q & \text{if } s/2 = a/q \in \mathbb{Q} \text{ in lowest terms,} \\ 0 & \text{if } s \notin \mathbb{Q}. \end{cases}$$
   In particular, Bourgain's full projection theorem holds unconditionally at every irrational $s \in (0, 2) \setminus \mathbb{Q}$, and is sharp at every rational $s = 2a/q$ via $M_a \times M_a$ over $\mathbb{F}_p[[t^q]]$.
4. **Theorem 1.4 (Unconditional $(s, 2s)$-Furstenberg $\varepsilon$-Improvement)**: For every $s \in (0, 1/2) \setminus \{1/D : D \ge 3\}$ and every Borel $(s, 2s)$-Furstenberg set $E \subseteq \mathbb{F}_p((t))^2$, $\dim_{\mathrm{H}}(E) \ge 2s + \eta(p, s) > 2s$, with the exact excluded set $\{1/D : D \ge 3\}$ attained by $\mathbb{F}_p[[t^D]]^2$.
5. **Theorem 1.5 (Unconditional Sum-Product and Borel Subring Classification)**: Quantitative $A + cA$ expansion and single-scale/upper-box sum-product $\max(\overline{\dim}_{\mathrm{B}}(A+A), \overline{\dim}_{\mathrm{B}}(A \cdot A)) \ge \alpha + \eta_{\mathrm{sp}}(p, \alpha)$ at every $\alpha \in (0, 1) \setminus \{1/D : D \ge 2\}$, implying that every Borel subring $R \subseteq \mathbb{F}_p((t))$ satisfies $\dim_{\mathrm{H}}(R) \in \{0, 1\} \cup \{1/D : D \ge 2\}$.

Section 6 transparently documents the $f \ge 2$ residue-field obstruction for $\mathbb{F}_{p^f}((t))$, reduces it in 10 lines to a Graded Linear Kneser Conjecture (Conjecture 6.1) with exact Matlis-duality 3-factor equivalence, and records a new Frobenius-tail tight family and Balandraud universal-kernel refutation.

## Repository Layout & Honest Verification Boundary

| Component | Path | Verification Scope |
| --- | --- | --- |
| Full Manuscript (2,137 lines, pure ASCII AMS-LaTeX) | `paper/main.tex` | Complete proofs of Theorems 1.1-1.5, Table 1, Table 2, Section 6, 24 references |
| Concise Paper Summary | `paper/charp_kneser_thomae_gmt.md` | High-level roadmap and Lean/Paper cross-index |
| Standalone Lean 4.36.0 Library (**12,681 lines**, 6 files) | `lean/CharpKneserGMT.lean` & `lean/CharpKneserGMT/*.lean` | **Tier 1** machine-verified (`Mathlib` + `teorth/pfr` only, 53 `#print axioms` strictly in `{propext, Classical.choice, Quot.sound}`) |
| Deterministic Dual-Litmus Numerics (0 random seeds) | `scripts/verify_kneser_thomae_gmt.py` | 8/8 controls (K1-K8) verifying Dyson-Mann, $\mathcal{Z}_T$, $R_m$ $L^2$, Sturmian non-concentration, Bourgain, Furstenberg $T_1$, sum-product, Frobenius-tail |
| Automated Audit Gate | `scripts/verify_lean_audit.py` | Live `lake build`, live `#print axioms`, forbidden-token scan, pure-ASCII LaTeX & closure check |

### Lean 4.36.0 Modules (`12,681 lines` total)

- `lean/CharpKneserGMT/KneserThomaeThresholds.lean` (902 lines): $\alpha_{\mathrm{Kneser}}$ left-continuity, closed form of $\gamma_{\mathrm{crit}}$, exact $\mathcal{Z}_T$ locus, Thomae diagonal $\tau_{\mathrm{Thomae}}$, global gap $1/2$, diagonal strictness, $R_D$-module and Sturmian inclusions, 3-slope cross-ratio & projective $T_1$ identities.
- `lean/CharpKneserGMT/FiniteDysonMannBohr.lean` (3,377 lines): Prefix-preserving two-scale Bohr-set regularity on $\mathbb{Z}/(2m)\mathbb{Z}$, 5-line maximal shift, 10-line exact finite Dyson-Mann-Kneser, and 1D popular sumset theorem (`popular_sumset_kneser_mann`).
- `lean/CharpKneserGMT/AsymmetricBSGPFR.lean` (2,111 lines): Dyadic popular-difference iteration with $\theta$-cancelling coset pullback, directed DRC + 4-step BSG, and `teorth/pfr` bounded-torsion PFR (`C_link_torsion p = 3072 p^3 + 15`).
- `lean/CharpKneserGMT/GreedyAndValuationEchelon.lean` (2,918 lines): `TruncRing` API, finite Madiman submodularity, weighted greedy subgroup extraction, coset Cauchy-Schwarz, $\sigma$-shrinking greedy intersection, valuation filtration, tree-branching Frostman bound, and ultrametric echelon spillover.
- `lean/CharpKneserGMT/UnconditionalL2AndBridges.lean` (3,291 lines): One-line subgroup homomorphism collapse (`subgroup_hom_sumset_bound`), end-to-end Theorem 1.1 (`unconditional_single_scale_energy_sets` and full probability-measure `unconditional_single_scale_L2_flattening`), exact $\pi_{m-2r}$ valuation-doubling Ruzsa bridge, and discrete single-scale sum-product (`unconditional_single_scale_sum_product`).
- `lean/CharpKneserGMT.lean` (82 lines): Root aggregator executing `#print axioms` on 53 core theorems.

All continuous Borel upgrades (Davies-Howroyd compact extraction, $G_{\delta\sigma}$ measurability, scale pigeonholing, valuation-shell pullback, ultrametric energy integral), single-scale geometric reductions for Theorems 1.3(a) and 1.4(i), and Kesten regularity asymptotics are proved rigorously in `paper/main.tex` (**Tier 2**; itemized in Table 1).

## Reproducing All Checks

Requirements: Python 3.11+ with `numpy` (`pip install numpy`), and [elan](https://github.com/leanprover/elan) for Lean 4.36.0 (`lean/lean-toolchain`).

```bash
# 0. Install Python dependency for the numerical suite
pip install numpy

# 1. Deterministic dual-litmus numerical controls (8/8, 0 random seeds)
python scripts/verify_kneser_thomae_gmt.py

# 2. Full Lean 4.36.0 build + live #print axioms + LaTeX & hygiene audit
python scripts/verify_lean_audit.py
```

## AI Attribution & Verification Transparency

The conceptualization, proof construction, manuscript drafting, numerical controls, and Lean 4.36.0 formalization benefited from AI-assisted mathematical research workflows under human direction, auditing, and release stewardship. Verification provenance rests on the Lean 4.36.0 kernel (`lake build CharpKneserGMT` and 53 `#print axioms` checks), deterministic zero-seed numerical controls (`verify_kneser_thomae_gmt.py`), automated cloud CI, and cold-start adversarial audits; the exact Tier 1 / Tier 2 boundary is itemized in Table 1 of `paper/main.tex`.

## License

MIT License (see `LICENSE`).
