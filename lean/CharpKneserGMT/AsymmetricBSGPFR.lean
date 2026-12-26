module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import PFR.TorsionEndgame

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open scoped Pointwise BigOperators Classical

/-!
# Asymmetric Balog-Szemerédi-Gowers + Torsion PFR Engine (Section 3, Link 1 Step 2)

Standalone Lean 4.36.0 formalization of the characteristic-`p` asymmetric BSG-PFR engine
for finite `p`-torsion abelian groups (`p ≥ 2`), corresponding 1-to-1 with Section 3 of
the paper:

* `sumRep`, `diffRep`, `additiveEnergy`: representation counts and additive energy `E(A, B)`.
* `C_link_torsion`: explicit polynomial exponent `3072 * p^3 + 15`.
* `dyadic_popular_difference_step`: forward dyadic-bucket popular-difference iteration step
  producing `B_next ⊆ B_cur - B_cur` in a uniform dyadic bucket
  `θ * |B_cur| ≤ diffRep B_cur d ≤ 2 * θ * |B_cur|` with Cauchy-Schwarz energy transfer.
* `coset_pullback_of_dyadic_bucket`: exact `θ`-cancelling coset-density pullback from
  `|B_next ∩ (z_* + K)| ≥ γ_* |B_next|` to `∃ z, |B_cur ∩ (z + K)| ≥ (γ_* * κ' / 2) * |B_cur|`,
  ruling out the `A = H₁ ∪ (H₃ + H₂), B₀ = H₂` obstruction.
* `directed_neighborhood_drc_bsg` / `directed_neighborhood_drc_bsg_doubling`: directed
  Dependent Random Choice + 4-step path injection BSG.
* `diffset_coset_covering_sq` / `pfr_subgroup_from_drc`: explicit `M^2`-coset covering of
  `B'_star - B'_star` via `PFR.TorsionEndgame` (`torsion_PFR`) and subgroup energy transfer.
* `coset_markov_of_subgroup_energy`: Markov extraction of a dense `K`-structured subset `A' ⊆ A`.
* `asymmetric_bsg_pfr_torsion`: complete Link 1 Step 2 theorem with explicit
  `hM_base : 8 ≤ M_G ^ δ₀` absorbing the `4^{-(2^j-1)}` factors and explicit `C_link_torsion`.
-/

namespace CharpKneserGMT.AsymmetricBSGPFR

section Helpers

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x
      calc ∑ y ∈ s, (f x - f y) ^ 2
          = ∑ y ∈ s, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) := by
            apply Finset.sum_congr rfl; intro y _; ring
        _ = (∑ _y ∈ s, (f x) ^ 2) - (∑ y ∈ s, 2 * f x * f y) + ∑ y ∈ s, (f y) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * f x * (∑ y ∈ s, f y) =
        2 * (∑ x ∈ s, f x) * (∑ y ∈ s, f y) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hmid]
    ring
  linarith only [hnn, hexp]

private lemma exists_ge_of_card_mul_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hsum : (s.card : ℝ) * c ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, c ≤ f x := by
  by_contra h
  push Not at h
  have hlt : ∑ x ∈ s, f x < ∑ _x ∈ s, c :=
    Finset.sum_lt_sum_of_nonempty hs (fun x hx => h x hx)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith only [hsum, hlt]

end Helpers

section AdditiveEnergy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Number of representations of `s` as `a + b` with `a ∈ A`, `b ∈ B`. -/
def sumRep (A B : Finset G) (s : G) : ℕ :=
  ((A ×ˢ B).filter (fun p => p.1 + p.2 = s)).card

/-- Number of representations of `d` as `a₁ - a₂` with `a₁, a₂ ∈ A`. -/
def diffRep (A : Finset G) (d : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 - p.2 = d)).card

/-- Additive energy `E(A, B) = ∑_{s ∈ A + B} r_{A+B}(s)^2`. -/
def additiveEnergy (A B : Finset G) : ℕ :=
  ∑ s ∈ A + B, (sumRep A B s) ^ 2

lemma sumRep_eq_zero_of_not_mem_add {A B : Finset G} {s : G} (hs : s ∉ A + B) :
    sumRep A B s = 0 := by
  unfold sumRep
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hsum
  apply hs
  rw [Finset.mem_product] at hp
  rw [← hsum]
  exact Finset.add_mem_add hp.1 hp.2

/-- Equivalence between `additiveEnergy A B` and the additive quadruple count. -/
theorem additiveEnergy_eq_card_quadruples (A B : Finset G) :
    additiveEnergy A B =
      (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card := by
  unfold additiveEnergy
  symm
  rw [Finset.card_eq_sum_card_fiberwise (t := A + B) (f := fun p => p.1.1 + p.1.2)]
  · apply Finset.sum_congr rfl
    intro s _hs
    unfold sumRep
    rw [sq, ← Finset.card_product]
    apply Finset.card_bij (fun p _ => p)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.2⟩, ⟨hp.1.1.2, hp.1.2.symm.trans hp.2⟩⟩
    · intro p₁ _ p₂ _ h
      exact h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨p, ⟨⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.trans hp.2.2.symm⟩, hp.1.2⟩, rfl⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.add_mem_add hp.1.1.1 hp.1.1.2

/-- Exact difference-energy identity `E(A, B) = ∑_{d ∈ A - A} r_{A-A}(d) r_{B-B}(d)`. -/
theorem additiveEnergy_eq_sum_diff_rep (A B : Finset G) :
    additiveEnergy A B = ∑ d ∈ A - A, diffRep A d * diffRep B d := by
  rw [additiveEnergy_eq_card_quadruples]
  rw [Finset.card_eq_sum_card_fiberwise (t := A - A) (f := fun p => p.1.1 - p.2.1)]
  · apply Finset.sum_congr rfl
    intro d _hd
    unfold diffRep
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => ((p.1.1, p.2.1), (p.2.2, p.1.2)))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨⟨hp.1.1.1.1, hp.1.1.2.1⟩, hp.2⟩, ⟨⟨hp.1.1.2.2, hp.1.1.1.2⟩, ?_⟩⟩
      have h1 : p.1.1 + p.1.2 = p.2.1 + p.2.2 := hp.1.2
      have h2 : p.1.1 - p.2.1 = d := hp.2
      rw [← h2]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, h1, add_comm])
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h]
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨((q.1.1, q.2.2), (q.1.2, q.2.1)), ?_, by simp⟩
      refine ⟨⟨⟨⟨hq.1.1.1, hq.2.1.2⟩, ⟨hq.1.1.2, hq.2.1.1⟩⟩, ?_⟩, hq.1.2⟩
      have hsub : q.1.1 - q.1.2 = q.2.1 - q.2.2 := hq.1.2.trans hq.2.2.symm
      have hadd := sub_eq_sub_iff_add_eq_add.mp hsub
      rw [add_comm q.1.2]
      exact hadd
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.sub_mem_sub hp.1.1.1 hp.1.2.1

lemma sum_sumRep_eq_sum_diffRep (A D : Finset G) :
    ∑ a ∈ A, sumRep A D a = ∑ d ∈ D, diffRep A d := by
  have h1 : ∑ a ∈ A, sumRep A D a =
      (((A ×ˢ D) ×ˢ A).filter (fun p => p.1.1 + p.1.2 = p.2)).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (t := A) (f := fun p => p.2)]
    · apply Finset.sum_congr rfl
      intro a ha
      unfold sumRep
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨hp.1.1.1, hp.1.2.trans hp.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q, a), ⟨⟨⟨hq.1, ha⟩, hq.2⟩, rfl⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.2
  have h2 : ∑ d ∈ D, diffRep A d =
      (((A ×ˢ A) ×ˢ D).filter (fun p => p.1.1 - p.1.2 = p.2)).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (t := D) (f := fun p => p.2)]
    · apply Finset.sum_congr rfl
      intro d hd
      unfold diffRep
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨hp.1.1.1, hp.1.2.trans hp.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q, d), ⟨⟨⟨hq.1, hd⟩, hq.2⟩, rfl⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.2
  rw [h1, h2]
  apply Finset.card_bij (fun p _ => ((p.2, p.1.1), p.1.2))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨⟨hp.1.2, hp.1.1.1⟩, hp.1.1.2⟩, sub_eq_of_eq_add' hp.2.symm⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp [h]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    refine ⟨((q.1.2, q.2), q.1.1), ⟨⟨⟨hq.1.1.2, hq.1.2⟩, hq.1.1.1⟩, ?_⟩, by simp⟩
    exact add_eq_of_eq_sub' hq.2.symm

/-- High difference representation density implies large additive energy `E(A, D)` via
Cauchy-Schwarz over `a ∈ A`. -/
theorem energy_of_high_diff_rep (A D : Finset G) {κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ d ∈ D, (κ / 2) * (A.card : ℝ) ≤ (diffRep A d : ℝ)) :
    (κ ^ 2 / 4) * (A.card : ℝ) * (D.card : ℝ) ^ 2 ≤ (additiveEnergy A D : ℝ) := by
  by_cases hA : A.card = 0
  · simp [hA]
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
  have hsum_lb : (κ / 2) * (A.card : ℝ) * (D.card : ℝ) ≤ ∑ a ∈ A, (sumRep A D a : ℝ) := by
    have heq : (∑ a ∈ A, (sumRep A D a : ℝ)) = ∑ d ∈ D, (diffRep A d : ℝ) := by
      exact_mod_cast sum_sumRep_eq_sum_diffRep A D
    rw [heq]
    calc (κ / 2) * (A.card : ℝ) * (D.card : ℝ)
        = ∑ _d ∈ D, (κ / 2) * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ d ∈ D, (diffRep A d : ℝ) := Finset.sum_le_sum hrep
  have hcs : (∑ a ∈ A, (sumRep A D a : ℝ)) ^ 2 ≤
      (A.card : ℝ) * ∑ a ∈ A, (sumRep A D a : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq_real A (fun a => (sumRep A D a : ℝ))
  have hsub : ∑ a ∈ A, (sumRep A D a : ℝ) ^ 2 ≤ (additiveEnergy A D : ℝ) := by
    unfold additiveEnergy
    push_cast
    calc ∑ a ∈ A, (sumRep A D a : ℝ) ^ 2
        = ∑ a ∈ A ∩ (A + D), (sumRep A D a : ℝ) ^ 2 := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro a _ ha_not
          have ha_not' : a ∉ A + D := fun h => ha_not (Finset.mem_inter.mpr ⟨‹_›, h⟩)
          simp [sumRep_eq_zero_of_not_mem_add ha_not']
      _ ≤ ∑ s ∈ A + D, (sumRep A D s : ℝ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          intro _ _ _; positivity
  have hsq : ((κ / 2) * (A.card : ℝ) * (D.card : ℝ)) ^ 2 ≤
      (A.card : ℝ) * (additiveEnergy A D : ℝ) := by
    have hnn : 0 ≤ (κ / 2) * (A.card : ℝ) * (D.card : ℝ) := by positivity
    calc ((κ / 2) * (A.card : ℝ) * (D.card : ℝ)) ^ 2
        ≤ (∑ a ∈ A, (sumRep A D a : ℝ)) ^ 2 := by gcongr
      _ ≤ (A.card : ℝ) * ∑ a ∈ A, (sumRep A D a : ℝ) ^ 2 := hcs
      _ ≤ (A.card : ℝ) * (additiveEnergy A D : ℝ) := by gcongr
  have hmul : (A.card : ℝ) * ((κ ^ 2 / 4) * (A.card : ℝ) * (D.card : ℝ) ^ 2) ≤
      (A.card : ℝ) * (additiveEnergy A D : ℝ) := by
    calc (A.card : ℝ) * ((κ ^ 2 / 4) * (A.card : ℝ) * (D.card : ℝ) ^ 2)
        = ((κ / 2) * (A.card : ℝ) * (D.card : ℝ)) ^ 2 := by ring
      _ ≤ (A.card : ℝ) * (additiveEnergy A D : ℝ) := hsq
  exact le_of_mul_le_mul_left hmul hA_pos

end AdditiveEnergy

section DirectedDRC

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma exists_good_center_drc
    (B_star D_star : Finset G) {ρ : ℝ} (hBne : B_star.Nonempty) (hρ_pos : 0 < ρ)
    (hedge : ρ * (B_star.card : ℝ) ^ 2 ≤
      (((B_star ×ˢ B_star).filter (fun p => p.1 - p.2 ∈ D_star)).card : ℝ)) :
    let N : G → Finset G := fun x => B_star.filter (fun y => x - y ∈ D_star)
    let codeg : G → G → ℕ := fun y₁ y₂ =>
      (B_star.filter (fun x => x - y₁ ∈ D_star ∧ x - y₂ ∈ D_star)).card
    let η₁ : ℝ := ρ ^ 2 / 128
    let badIn : G → ℕ := fun x =>
      ((N x ×ˢ N x).filter (fun p => (codeg p.1 p.2 : ℝ) < η₁ * (B_star.card : ℝ))).card
    ∃ x₀ ∈ B_star,
      (ρ ^ 2 / 2) * (B_star.card : ℝ) ^ 2 ≤ ((N x₀).card : ℝ) ^ 2 - 64 * (badIn x₀ : ℝ) := by
  intro N codeg η₁ badIn
  have hB_pos : (0 : ℝ) < (B_star.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hsum_deg : ∑ x ∈ B_star, (N x).card =
      ((B_star ×ˢ B_star).filter (fun p => p.1 - p.2 ∈ D_star)).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (t := B_star) (f := fun p => p.1)]
    · apply Finset.sum_congr rfl
      intro x hx
      apply Finset.card_bij (fun p _ => p.2)
      · intro p hp
        simp only [N, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      · intro y hy
        simp only [N, Finset.mem_filter, Finset.mem_product] at hy ⊢
        exact ⟨(x, y), ⟨⟨⟨hx, hy.1⟩, hy.2⟩, rfl⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
  have hsum_sq : ρ ^ 2 * (B_star.card : ℝ) ^ 3 ≤ ∑ x ∈ B_star, ((N x).card : ℝ) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq_real B_star (fun x => ((N x).card : ℝ))
    have hdeg_r : ρ * (B_star.card : ℝ) ^ 2 ≤ ∑ x ∈ B_star, ((N x).card : ℝ) := by
      have : (∑ x ∈ B_star, ((N x).card : ℝ)) =
          (((B_star ×ˢ B_star).filter (fun p => p.1 - p.2 ∈ D_star)).card : ℝ) := by
        exact_mod_cast hsum_deg
      linarith only [hedge, this]
    have hnn : 0 ≤ ρ * (B_star.card : ℝ) ^ 2 := by positivity
    have hsq : (ρ * (B_star.card : ℝ) ^ 2) ^ 2 ≤
        (B_star.card : ℝ) * ∑ x ∈ B_star, ((N x).card : ℝ) ^ 2 :=
      le_trans (by gcongr) hcs
    have hmul : (B_star.card : ℝ) * (ρ ^ 2 * (B_star.card : ℝ) ^ 3) ≤
        (B_star.card : ℝ) * ∑ x ∈ B_star, ((N x).card : ℝ) ^ 2 := by
      calc (B_star.card : ℝ) * (ρ ^ 2 * (B_star.card : ℝ) ^ 3)
          = (ρ * (B_star.card : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (B_star.card : ℝ) * ∑ x ∈ B_star, ((N x).card : ℝ) ^ 2 := hsq
    exact le_of_mul_le_mul_left hmul hB_pos
  let Bad : Finset (G × G) :=
    (B_star ×ˢ B_star).filter (fun p => (codeg p.1 p.2 : ℝ) < η₁ * (B_star.card : ℝ))
  let Triples : Finset (G × (G × G)) :=
    (B_star ×ˢ (B_star ×ˢ B_star)).filter (fun t =>
      t.1 - t.2.1 ∈ D_star ∧ t.1 - t.2.2 ∈ D_star ∧
      (codeg t.2.1 t.2.2 : ℝ) < η₁ * (B_star.card : ℝ))
  have htri_left : ∑ x ∈ B_star, badIn x = Triples.card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (t := B_star) (f := Prod.fst)]
    · apply Finset.sum_congr rfl
      intro x hx
      apply Finset.card_bij (fun t _ => t.2)
      · intro t ht
        simp only [Triples, N, Finset.mem_filter, Finset.mem_product] at ht ⊢
        refine ⟨⟨⟨ht.1.1.2.1, ?_⟩, ⟨ht.1.1.2.2, ?_⟩⟩, ht.1.2.2.2⟩
        · simpa [ht.2] using ht.1.2.1
        · simpa [ht.2] using ht.1.2.2.1
      · intro t₁ ht₁ t₂ ht₂ h
        simp only [Finset.mem_filter] at ht₁ ht₂
        exact Prod.ext (ht₁.2.trans ht₂.2.symm) h
      · intro p hp
        simp only [Triples, N, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(x, p), ⟨⟨⟨hx, ⟨hp.1.1.1, hp.1.2.1⟩⟩, ⟨hp.1.1.2, hp.1.2.2, hp.2⟩⟩, rfl⟩, rfl⟩
    · intro t ht
      simp only [Triples, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht
      exact ht.1.1
  have htri_right : ∑ p ∈ Bad, codeg p.1 p.2 = Triples.card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (t := Bad) (f := Prod.snd)]
    · apply Finset.sum_congr rfl
      intro p hp
      simp only [Bad, Finset.mem_filter, Finset.mem_product] at hp
      apply Finset.card_bij (fun t _ => t.1)
      · intro t ht
        simp only [Triples, Finset.mem_filter, Finset.mem_product] at ht ⊢
        exact ⟨ht.1.1.1, by simpa [ht.2] using ht.1.2.1, by simpa [ht.2] using ht.1.2.2.1⟩
      · intro t₁ ht₁ t₂ ht₂ h
        simp only [Finset.mem_filter] at ht₁ ht₂
        exact Prod.ext h (ht₁.2.trans ht₂.2.symm)
      · intro x hx
        simp only [Triples, Finset.mem_filter, Finset.mem_product] at hx ⊢
        exact ⟨(x, p), ⟨⟨⟨hx.1, hp.1⟩, ⟨hx.2.1, hx.2.2, hp.2⟩⟩, rfl⟩, rfl⟩
    · intro t ht
      simp only [Triples, Bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
      exact ⟨ht.1.2, ht.2.2.2⟩
  have hsum_bad : ∑ x ∈ B_star, (badIn x : ℝ) ≤ (ρ ^ 2 / 128) * (B_star.card : ℝ) ^ 3 := by
    have heq : (∑ x ∈ B_star, (badIn x : ℝ)) = ∑ p ∈ Bad, (codeg p.1 p.2 : ℝ) := by
      exact_mod_cast htri_left.trans htri_right.symm
    rw [heq]
    have hcard_bad : (Bad.card : ℝ) ≤ (B_star.card : ℝ) ^ 2 := by
      have hsub : Bad.card ≤ (B_star ×ˢ B_star).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, ← sq] at hsub
      exact_mod_cast hsub
    calc ∑ p ∈ Bad, (codeg p.1 p.2 : ℝ)
        ≤ ∑ _p ∈ Bad, η₁ * (B_star.card : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Bad, Finset.mem_filter] at hp
          exact le_of_lt hp.2
      _ = (Bad.card : ℝ) * (η₁ * (B_star.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B_star.card : ℝ) ^ 2 * (η₁ * (B_star.card : ℝ)) := by
          have : 0 ≤ η₁ * (B_star.card : ℝ) := by positivity
          gcongr
      _ = (ρ ^ 2 / 128) * (B_star.card : ℝ) ^ 3 := by simp only [η₁]; ring
  have htot : (B_star.card : ℝ) * ((ρ ^ 2 / 2) * (B_star.card : ℝ) ^ 2) ≤
      ∑ x ∈ B_star, (((N x).card : ℝ) ^ 2 - 64 * (badIn x : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hsum_sq, hsum_bad]
  exact exists_ge_of_card_mul_le_sum B_star hBne
    (fun x => ((N x).card : ℝ) ^ 2 - 64 * (badIn x : ℝ)) htot

private lemma path_count_four_steps
    (B_star D_star B'_star : Finset G) {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hmid : ∀ y₁ ∈ B'_star, ∀ y₂ ∈ B'_star,
      (2 / 3 : ℝ) * (B'_star.card : ℝ) ≤
        ((B'_star.filter (fun w =>
          η₁ * (B_star.card : ℝ) ≤
            ((B_star.filter (fun x => x - y₁ ∈ D_star ∧ x - w ∈ D_star)).card : ℝ) ∧
          η₁ * (B_star.card : ℝ) ≤
            ((B_star.filter (fun x => x - w ∈ D_star ∧ x - y₂ ∈ D_star)).card : ℝ))).card : ℝ)) :
    ((B'_star - B'_star).card : ℝ) * ((2 / 3 : ℝ) * (B'_star.card : ℝ)) *
      (η₁ * (B_star.card : ℝ)) ^ 2 ≤ (D_star.card : ℝ) ^ 4 := by
  let CommonIn : G → G → Finset G := fun y z =>
    B_star.filter (fun x => x - y ∈ D_star ∧ x - z ∈ D_star)
  let GoodMid : G → G → Finset G := fun y₁ y₂ =>
    B'_star.filter (fun w =>
      η₁ * (B_star.card : ℝ) ≤ ((CommonIn y₁ w).card : ℝ) ∧
      η₁ * (B_star.card : ℝ) ≤ ((CommonIn w y₂).card : ℝ))
  let rep : G → G × G := fun d =>
    if hd : d ∈ B'_star - B'_star then
      let h := Finset.mem_sub.mp hd
      let y₁ := Classical.choose h
      let h1 := Classical.choose_spec h
      let y₂ := Classical.choose h1.2
      (y₁, y₂)
    else (0, 0)
  have hrep_spec : ∀ d ∈ B'_star - B'_star,
      (rep d).1 ∈ B'_star ∧ (rep d).2 ∈ B'_star ∧ (rep d).1 - (rep d).2 = d := by
    intro d hd
    dsimp only [rep]
    simp only [hd, ↓reduceDIte]
    set h := Finset.mem_sub.mp hd
    set h1 := Classical.choose_spec h
    set h2 := Classical.choose_spec h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  let Paths : Finset (Σ _d : G, Σ _w : G, G × G) :=
    (B'_star - B'_star).sigma (fun d =>
      (GoodMid (rep d).1 (rep d).2).sigma (fun w =>
        CommonIn (rep d).1 w ×ˢ CommonIn w (rep d).2))
  let Φ : (Σ _d : G, Σ _w : G, G × G) → (G × G) × (G × G) :=
    fun t => ((t.2.2.1 - (rep t.1).1, t.2.2.1 - t.2.1), (t.2.2.2 - t.2.1, t.2.2.2 - (rep t.1).2))
  have hPaths_le : Paths.card ≤ ((D_star ×ˢ D_star) ×ˢ (D_star ×ˢ D_star)).card := by
    apply Finset.card_le_card_of_injOn Φ
    · intro t ht
      rcases t with ⟨d, ⟨w, ⟨x₁, x₂⟩⟩⟩
      simp only [Paths, CommonIn, Φ, Finset.mem_coe, Finset.mem_sigma, Finset.mem_product,
        Finset.mem_filter] at ht ⊢
      exact ⟨⟨ht.2.2.1.2.1, ht.2.2.1.2.2⟩, ⟨ht.2.2.2.2.1, ht.2.2.2.2.2⟩⟩
    · intro t₁ ht₁ t₂ ht₂ hEq
      rcases t₁ with ⟨d₁, ⟨w₁, ⟨x₁, x₂⟩⟩⟩
      rcases t₂ with ⟨d₂, ⟨w₂, ⟨x₁', x₂'⟩⟩⟩
      simp only [Paths, Finset.mem_coe, Finset.mem_sigma] at ht₁ ht₂
      have hd1 := (hrep_spec d₁ ht₁.1).2.2
      have hd2 := (hrep_spec d₂ ht₂.1).2.2
      simp only [Φ, Prod.mk.injEq] at hEq
      obtain ⟨⟨he1, he2⟩, ⟨he3, he4⟩⟩ := hEq
      have hd_eq : d₁ = d₂ := by
        calc d₁ = (rep d₁).1 - (rep d₁).2 := hd1.symm
          _ = -(x₁ - (rep d₁).1) + (x₁ - w₁) - (x₂ - w₁) + (x₂ - (rep d₁).2) := by abel
          _ = -(x₁' - (rep d₂).1) + (x₁' - w₂) - (x₂' - w₂) + (x₂' - (rep d₂).2) := by
            rw [he1, he2, he3, he4]
          _ = (rep d₂).1 - (rep d₂).2 := by abel
          _ = d₂ := hd2
      subst hd_eq
      have hx1 : x₁ = x₁' := sub_left_inj.mp he1
      subst hx1
      have hw : w₁ = w₂ := sub_right_inj.mp he2
      subst hw
      have hx2 : x₂ = x₂' := sub_left_inj.mp he4
      subst hx2
      rfl
  have hD4 : (((D_star ×ˢ D_star) ×ˢ (D_star ×ˢ D_star)).card : ℝ) = (D_star.card : ℝ) ^ 4 := by
    simp only [Finset.card_product, Nat.cast_mul]
    ring
  have hPaths_eq : (Paths.card : ℝ) =
      ∑ d ∈ B'_star - B'_star, ∑ w ∈ GoodMid (rep d).1 (rep d).2,
        ((CommonIn (rep d).1 w).card : ℝ) * ((CommonIn w (rep d).2).card : ℝ) := by
    simp only [Paths, Finset.card_sigma, Finset.card_product]
    push_cast
    rfl
  have hPaths_lb :
      ((B'_star - B'_star).card : ℝ) * ((2 / 3 : ℝ) * (B'_star.card : ℝ)) *
        (η₁ * (B_star.card : ℝ)) ^ 2 ≤ (Paths.card : ℝ) := by
    rw [hPaths_eq]
    have hnn_η : 0 ≤ η₁ * (B_star.card : ℝ) := by positivity
    calc ((B'_star - B'_star).card : ℝ) * ((2 / 3 : ℝ) * (B'_star.card : ℝ)) *
          (η₁ * (B_star.card : ℝ)) ^ 2
        = ∑ _d ∈ B'_star - B'_star,
            ((2 / 3 : ℝ) * (B'_star.card : ℝ)) * (η₁ * (B_star.card : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ d ∈ B'_star - B'_star, ∑ w ∈ GoodMid (rep d).1 (rep d).2,
            ((CommonIn (rep d).1 w).card : ℝ) * ((CommonIn w (rep d).2).card : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          have hr := hrep_spec d hd
          have hgm := hmid (rep d).1 hr.1 (rep d).2 hr.2.1
          calc ((2 / 3 : ℝ) * (B'_star.card : ℝ)) * (η₁ * (B_star.card : ℝ)) ^ 2
              ≤ ((GoodMid (rep d).1 (rep d).2).card : ℝ) * (η₁ * (B_star.card : ℝ)) ^ 2 := by
                gcongr
            _ = ∑ _w ∈ GoodMid (rep d).1 (rep d).2, (η₁ * (B_star.card : ℝ)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ w ∈ GoodMid (rep d).1 (rep d).2,
                  ((CommonIn (rep d).1 w).card : ℝ) * ((CommonIn w (rep d).2).card : ℝ) := by
                apply Finset.sum_le_sum
                intro w hw
                simp only [GoodMid, Finset.mem_filter] at hw
                rw [sq]
                exact mul_le_mul hw.2.1 hw.2.2 hnn_η (le_trans hnn_η hw.2.1)
  have hPaths_le_r : (Paths.card : ℝ) ≤ (D_star.card : ℝ) ^ 4 := by
    rw [← hD4]
    exact_mod_cast hPaths_le
  exact le_trans hPaths_lb hPaths_le_r

/-- Directed-neighborhood Dependent Random Choice + Balog-Szemerédi-Gowers theorem
with exact 1/64 bad-pair threshold and 4-step path injection into `D_star^4`. -/
theorem directed_neighborhood_drc_bsg
    (B_star D_star : Finset G) {ρ : ℝ} (hBne : B_star.Nonempty)
    (hρ_pos : 0 < ρ) (_hρ_le : ρ ≤ 1)
    (hedge : ρ * (B_star.card : ℝ) ^ 2 ≤
      (((B_star ×ˢ B_star).filter (fun p => p.1 - p.2 ∈ D_star)).card : ℝ)) :
    ∃ x₀ ∈ B_star, ∃ B'_star : Finset G,
      B'_star ⊆ B_star.filter (fun y => x₀ - y ∈ D_star) ∧
      B'_star.Nonempty ∧
      (ρ / 2) * (B_star.card : ℝ) ≤ (B'_star.card : ℝ) ∧
      ((B'_star - B'_star).card : ℝ) * ((2 / 3 : ℝ) * (B'_star.card : ℝ)) *
        ((ρ ^ 2 / 128) * (B_star.card : ℝ)) ^ 2 ≤ (D_star.card : ℝ) ^ 4 := by
  let N : G → Finset G := fun x => B_star.filter (fun y => x - y ∈ D_star)
  let codeg : G → G → ℕ := fun y₁ y₂ =>
    (B_star.filter (fun x => x - y₁ ∈ D_star ∧ x - y₂ ∈ D_star)).card
  let η₁ : ℝ := ρ ^ 2 / 128
  let badIn : G → ℕ := fun x =>
    ((N x ×ˢ N x).filter (fun p => (codeg p.1 p.2 : ℝ) < η₁ * (B_star.card : ℝ))).card
  obtain ⟨x₀, hx₀, hcenter⟩ := exists_good_center_drc B_star D_star hBne hρ_pos hedge
  let U₀ : Finset G := N x₀
  have hB_pos : (0 : ℝ) < (B_star.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hU₀_sq : (ρ ^ 2 / 2) * (B_star.card : ℝ) ^ 2 ≤ (U₀.card : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ 64 * (badIn x₀ : ℝ) := by positivity
    linarith only [hcenter, hnn]
  have hU₀_pos : (0 : ℝ) < (U₀.card : ℝ) := by
    by_contra hle
    push Not at hle
    have hzero : (U₀.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hzero] at hU₀_sq
    have : (0 : ℝ) < (ρ ^ 2 / 2) * (B_star.card : ℝ) ^ 2 := by positivity
    linarith only [hU₀_sq, this]
  have hbad_lt : 64 * (badIn x₀ : ℝ) < (U₀.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < (ρ ^ 2 / 2) * (B_star.card : ℝ) ^ 2 := by positivity
    linarith only [hcenter, this]
  let degBad : G → ℕ := fun y =>
    (U₀.filter (fun z => (codeg y z : ℝ) < η₁ * (B_star.card : ℝ))).card
  have hsum_degBad : ∑ y ∈ U₀, degBad y = badIn x₀ := by
    symm
    dsimp only [badIn]
    rw [Finset.card_eq_sum_card_fiberwise (t := U₀) (f := Prod.fst)]
    · apply Finset.sum_congr rfl
      intro y hy
      dsimp only [degBad]
      apply Finset.card_bij (fun p _ => p.2)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_product] at hz ⊢
        exact ⟨(y, z), ⟨⟨⟨hy, hz.1⟩, hz.2⟩, rfl⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
  let U_bad : Finset G := U₀.filter (fun y => (1 / 8 : ℝ) * (U₀.card : ℝ) < (degBad y : ℝ))
  let B'_star : Finset G := U₀.filter (fun y => (degBad y : ℝ) ≤ (1 / 8 : ℝ) * (U₀.card : ℝ))
  have hU_bad_lt : (U_bad.card : ℝ) < (1 / 8 : ℝ) * (U₀.card : ℝ) := by
    have h1 : (U_bad.card : ℝ) * ((1 / 8 : ℝ) * (U₀.card : ℝ)) ≤
        ∑ y ∈ U_bad, (degBad y : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro y hy
      simp only [U_bad, Finset.mem_filter] at hy
      exact le_of_lt hy.2
    have h2 : ∑ y ∈ U_bad, (degBad y : ℝ) ≤ (badIn x₀ : ℝ) := by
      have : (∑ y ∈ U₀, (degBad y : ℝ)) = (badIn x₀ : ℝ) := by exact_mod_cast hsum_degBad
      rw [← this]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro _ _ _; positivity
    have h3 : (U_bad.card : ℝ) * ((1 / 8 : ℝ) * (U₀.card : ℝ)) <
        ((1 / 8 : ℝ) * (U₀.card : ℝ)) * ((1 / 8 : ℝ) * (U₀.card : ℝ)) := by
      nlinarith only [h1, h2, hbad_lt]
    have hpos8 : (0 : ℝ) < (1 / 8 : ℝ) * (U₀.card : ℝ) := by positivity
    exact lt_of_mul_lt_mul_right h3 (le_of_lt hpos8)
  have hpart : U_bad.card + B'_star.card = U₀.card := by
    have h := Finset.card_filter_add_card_filter_not (s := U₀)
      (p := fun y => (1 / 8 : ℝ) * (U₀.card : ℝ) < (degBad y : ℝ))
    simpa only [U_bad, B'_star, not_lt] using h
  have hB'_ge_U₀ : (3 / 4 : ℝ) * (U₀.card : ℝ) ≤ (B'_star.card : ℝ) := by
    have hpart_r : (U_bad.card : ℝ) + (B'_star.card : ℝ) = (U₀.card : ℝ) := by exact_mod_cast hpart
    linarith only [hpart_r, hU_bad_lt, hU₀_pos]
  have hB'_ge_B : (ρ / 2) * (B_star.card : ℝ) ≤ (B'_star.card : ℝ) := by
    have hsq : ((ρ / 2) * (B_star.card : ℝ)) ^ 2 ≤ (B'_star.card : ℝ) ^ 2 := by
      have h1 : ((ρ / 2) * (B_star.card : ℝ)) ^ 2 ≤ ((3 / 4 : ℝ) * (U₀.card : ℝ)) ^ 2 := by
        nlinarith only [hU₀_sq]
      have h2 : ((3 / 4 : ℝ) * (U₀.card : ℝ)) ^ 2 ≤ (B'_star.card : ℝ) ^ 2 := by
        have hnn : 0 ≤ (3 / 4 : ℝ) * (U₀.card : ℝ) := by positivity
        gcongr
      exact le_trans h1 h2
    have hnn1 : 0 ≤ (ρ / 2) * (B_star.card : ℝ) := by positivity
    have hnn2 : 0 ≤ (B'_star.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hsq, hnn1, hnn2]
  have hB'_ne : B'_star.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : (B'_star.card : ℝ) = 0 := by simp [hemp]
    have hpos : (0 : ℝ) < (ρ / 2) * (B_star.card : ℝ) := by positivity
    linarith only [hB'_ge_B, this, hpos]
  have hcodeg_symm : ∀ y₁ y₂ : G, codeg y₁ y₂ = codeg y₂ y₁ := by
    intro y₁ y₂
    unfold codeg
    congr 1; ext x; simp only [Finset.mem_filter]; tauto
  have hmid : ∀ y₁ ∈ B'_star, ∀ y₂ ∈ B'_star,
      (2 / 3 : ℝ) * (B'_star.card : ℝ) ≤
        ((B'_star.filter (fun w =>
          η₁ * (B_star.card : ℝ) ≤ ((codeg y₁ w) : ℝ) ∧
          η₁ * (B_star.card : ℝ) ≤ ((codeg w y₂) : ℝ))).card : ℝ) := by
    intro y₁ hy₁ y₂ hy₂
    let Bad1 : Finset G := U₀.filter (fun w => (codeg y₁ w : ℝ) < η₁ * (B_star.card : ℝ))
    let Bad2 : Finset G := U₀.filter (fun w => (codeg y₂ w : ℝ) < η₁ * (B_star.card : ℝ))
    let Good : Finset G := B'_star.filter (fun w =>
      η₁ * (B_star.card : ℝ) ≤ ((codeg y₁ w) : ℝ) ∧
      η₁ * (B_star.card : ℝ) ≤ ((codeg w y₂) : ℝ))
    have hcov : B'_star ⊆ Good ∪ (Bad1 ∪ Bad2) := by
      intro w hw
      have hwU : w ∈ U₀ := (Finset.mem_filter.mp hw).1
      by_cases h1 : η₁ * (B_star.card : ℝ) ≤ (codeg y₁ w : ℝ)
      · by_cases h2 : η₁ * (B_star.card : ℝ) ≤ (codeg w y₂ : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1, h2⟩)
        · apply Finset.mem_union_right
          apply Finset.mem_union_right
          simp only [Bad2, Finset.mem_filter]
          exact ⟨hwU, by rw [hcodeg_symm y₂ w]; exact lt_of_not_ge h2⟩
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hwU, lt_of_not_ge h1⟩
    have hcard_le : B'_star.card ≤ Good.card + Bad1.card + Bad2.card := by
      calc B'_star.card
          ≤ (Good ∪ (Bad1 ∪ Bad2)).card := Finset.card_le_card hcov
        _ ≤ Good.card + (Bad1 ∪ Bad2).card := Finset.card_union_le _ _
        _ ≤ Good.card + (Bad1.card + Bad2.card) := by
            have := Finset.card_union_le Bad1 Bad2; omega
        _ = Good.card + Bad1.card + Bad2.card := by omega
    have hcard_r : (B'_star.card : ℝ) ≤ (Good.card : ℝ) + (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      exact_mod_cast hcard_le
    have hbad1_le : (Bad1.card : ℝ) ≤ (1 / 8 : ℝ) * (U₀.card : ℝ) := (Finset.mem_filter.mp hy₁).2
    have hbad2_le : (Bad2.card : ℝ) ≤ (1 / 8 : ℝ) * (U₀.card : ℝ) := (Finset.mem_filter.mp hy₂).2
    linarith only [hcard_r, hbad1_le, hbad2_le, hB'_ge_U₀]
  have hpath := path_count_four_steps B_star D_star B'_star (by positivity : 0 ≤ η₁) hmid
  exact ⟨x₀, hx₀, B'_star, Finset.filter_subset _ _, hB'_ne, hB'_ge_B, hpath⟩

/-- Doubling-constant corollary of `directed_neighborhood_drc_bsg`:
`|B'_star - B'_star| ≤ (2^17 / ρ^6) * (|D_star| / |B_star|)^4 * |B'_star|`. -/
theorem directed_neighborhood_drc_bsg_doubling
    (B_star D_star : Finset G) {ρ : ℝ} (hBne : B_star.Nonempty)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hedge : ρ * (B_star.card : ℝ) ^ 2 ≤
      (((B_star ×ˢ B_star).filter (fun p => p.1 - p.2 ∈ D_star)).card : ℝ)) :
    ∃ x₀ ∈ B_star, ∃ B'_star : Finset G,
      B'_star ⊆ B_star.filter (fun y => x₀ - y ∈ D_star) ∧
      B'_star.Nonempty ∧
      (ρ / 2) * (B_star.card : ℝ) ≤ (B'_star.card : ℝ) ∧
      ((B'_star - B'_star).card : ℝ) ≤
        ((2 : ℝ) ^ 17 / ρ ^ 6) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 * (B'_star.card : ℝ) := by
  obtain ⟨x₀, hx₀, B'_star, hsub, hB'ne, hB'sz, hpath⟩ :=
    directed_neighborhood_drc_bsg B_star D_star hBne hρ_pos hρ_le hedge
  refine ⟨x₀, hx₀, B'_star, hsub, hB'ne, hB'sz, ?_⟩
  have hB_pos : (0 : ℝ) < (B_star.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hB'_pos : (0 : ℝ) < (B'_star.card : ℝ) := Nat.cast_pos.mpr hB'ne.card_pos
  have hden_pos : (0 : ℝ) <
      ((2 / 3 : ℝ) * (B'_star.card : ℝ)) * ((ρ ^ 2 / 128) * (B_star.card : ℝ)) ^ 2 := by
    positivity
  have h1 : ((B'_star - B'_star).card : ℝ) ≤
      (D_star.card : ℝ) ^ 4 /
        (((2 / 3 : ℝ) * (B'_star.card : ℝ)) * ((ρ ^ 2 / 128) * (B_star.card : ℝ)) ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    linarith only [hpath]
  have hratio : (B_star.card : ℝ) ^ 2 / (B'_star.card : ℝ) ^ 2 ≤ 4 / ρ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnn : 0 ≤ (ρ / 2) * (B_star.card : ℝ) := by positivity
    have hsq : ((ρ / 2) * (B_star.card : ℝ)) ^ 2 ≤ (B'_star.card : ℝ) ^ 2 := by gcongr
    linarith only [hsq]
  have hstep : (D_star.card : ℝ) ^ 4 /
        (((2 / 3 : ℝ) * (B'_star.card : ℝ)) * ((ρ ^ 2 / 128) * (B_star.card : ℝ)) ^ 2) =
      (24576 / ρ ^ 4) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        ((B_star.card : ℝ) ^ 2 / (B'_star.card : ℝ) ^ 2) * (B'_star.card : ℝ) := by
    field_simp
    ring
  rw [hstep] at h1
  have h2 : (24576 / ρ ^ 4) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        ((B_star.card : ℝ) ^ 2 / (B'_star.card : ℝ) ^ 2) * (B'_star.card : ℝ) ≤
      (24576 / ρ ^ 4) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        (4 / ρ ^ 2) * (B'_star.card : ℝ) := by
    have hnn1 : 0 ≤ (24576 / ρ ^ 4) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 := by positivity
    have hnn2 : 0 ≤ (B'_star.card : ℝ) := le_of_lt hB'_pos
    have hm := mul_le_mul_of_nonneg_left hratio hnn1
    exact mul_le_mul_of_nonneg_right hm hnn2
  have h3 : (24576 / ρ ^ 4) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        (4 / ρ ^ 2) * (B'_star.card : ℝ) ≤
      ((2 : ℝ) ^ 17 / ρ ^ 6) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 * (B'_star.card : ℝ) := by
    have hcoeff : (24576 : ℝ) * 4 ≤ (2 : ℝ) ^ 17 := by norm_num
    have hnn : 0 ≤ ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 * (B'_star.card : ℝ) / ρ ^ 6 := by
      positivity
    have hmul : (24576 * 4 : ℝ) * (((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        (B'_star.card : ℝ) / ρ ^ 6) ≤
      ((2 : ℝ) ^ 17) * (((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        (B'_star.card : ℝ) / ρ ^ 6) :=
      mul_le_mul_of_nonneg_right hcoeff hnn
    have hL : (24576 / ρ ^ 4) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        (4 / ρ ^ 2) * (B'_star.card : ℝ) =
      (24576 * 4 : ℝ) * (((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        (B'_star.card : ℝ) / ρ ^ 6) := by field_simp
    have hR : ((2 : ℝ) ^ 17 / ρ ^ 6) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        (B'_star.card : ℝ) =
      ((2 : ℝ) ^ 17) * (((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
        (B'_star.card : ℝ) / ρ ^ 6) := by field_simp
    linarith only [hmul, hL, hR]
  exact le_trans h1 (le_trans h2 h3)

end DirectedDRC

section EnergyTransferAndCosets

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma diffRep_image_sub_left (B : Finset G) (x₀ d : G) :
    diffRep (B.image (fun y => x₀ - y)) d = diffRep B d := by
  unfold diffRep
  apply Finset.card_bij (fun p _ => (x₀ - p.2, x₀ - p.1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    rcases hp.1.1 with ⟨y₁, hy₁, h1⟩
    rcases hp.1.2 with ⟨y₂, hy₂, h2⟩
    refine ⟨⟨by rw [← h2]; simpa using hy₂, by rw [← h1]; simpa using hy₁⟩, ?_⟩
    have heq : (x₀ - p.2) - (x₀ - p.1) = p.1 - p.2 := by abel
    rw [heq, hp.2]
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (sub_right_inj.mp h.2) (sub_right_inj.mp h.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
    refine ⟨(x₀ - q.2, x₀ - q.1), ⟨⟨⟨q.2, hq.1.2, rfl⟩, ⟨q.1, hq.1.1, rfl⟩⟩, ?_⟩, by simp⟩
    have heq : (x₀ - q.2) - (x₀ - q.1) = q.1 - q.2 := by abel
    rw [heq, hq.2]

/-- Any subset `B''` of the directed out-neighborhood `{y ∈ B_star | x₀ - y ∈ D_star}`
inherits full Cauchy-Schwarz additive energy with `A`. -/
theorem x0_diff_cauchy_schwarz_energy
    (A B_star D_star B'' : Finset G) (x₀ : G) {κ : ℝ} (hκ : 0 ≤ κ)
    (hsub : B'' ⊆ B_star.filter (fun y => x₀ - y ∈ D_star))
    (hrep : ∀ d ∈ D_star, (κ / 2) * (A.card : ℝ) ≤ (diffRep A d : ℝ)) :
    (κ ^ 2 / 4) * (A.card : ℝ) * (B''.card : ℝ) ^ 2 ≤ (additiveEnergy A B'' : ℝ) := by
  let D' : Finset G := B''.image (fun y => x₀ - y)
  have hcard : D'.card = B''.card :=
    Finset.card_image_of_injective B'' (fun _ _ h => sub_right_inj.mp h)
  have hD'sub : D' ⊆ D_star := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨y, hy, rfl⟩
    exact (Finset.mem_filter.mp (hsub hy)).2
  have hE : additiveEnergy A D' = additiveEnergy A B'' := by
    rw [additiveEnergy_eq_sum_diff_rep, additiveEnergy_eq_sum_diff_rep]
    apply Finset.sum_congr rfl
    intro d _hd
    rw [diffRep_image_sub_left]
  have h := energy_of_high_diff_rep A D' hκ (fun d hd => hrep d (hD'sub hd))
  rw [hcard, hE] at h
  exact h

/-- Explicit `M^2`-coset covering of a difference set: if `S ⊆ c + K`, then
`S - S ⊆ (c - c) + K` and `|c - c| ≤ |c|^2`. -/
theorem diffset_coset_covering_sq [Fintype G]
    (S c : Finset G) (K : AddSubgroup G)
    (hcov : S ⊆ c + (K : Set G).toFinset) :
    let Kfin : Finset G := (K : Set G).toFinset
    S - S ⊆ (c - c) + Kfin ∧ ((c - c).card : ℝ) ≤ (c.card : ℝ) ^ 2 := by
  intro Kfin
  constructor
  · intro d hd
    rcases Finset.mem_sub.mp hd with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    rcases Finset.mem_add.mp (hcov hs₁) with ⟨z₁, hz₁, k₁, hk₁, rfl⟩
    rcases Finset.mem_add.mp (hcov hs₂) with ⟨z₂, hz₂, k₂, hk₂, rfl⟩
    have hEq : (z₁ + k₁) - (z₂ + k₂) = (z₁ - z₂) + (k₁ - k₂) := by abel
    rw [hEq]
    refine Finset.add_mem_add (Finset.sub_mem_sub hz₁ hz₂) ?_
    exact Set.mem_toFinset.mpr (K.sub_mem (Set.mem_toFinset.mp hk₁) (Set.mem_toFinset.mp hk₂))
  · have hcard : (c - c).card ≤ c.card * c.card := by
      calc (c - c).card
          = ((c ×ˢ c).image (fun p => p.1 - p.2)).card := by congr 1
        _ ≤ (c ×ˢ c).card := Finset.card_image_le
        _ = c.card * c.card := Finset.card_product c c
    rw [sq]
    exact_mod_cast hcard

/-- Exact subgroup additive energy identity:
`E(A, Kfin) = |Kfin| * ∑ a ∈ A, |{a' ∈ A | a' - a ∈ K}|`. -/
theorem additiveEnergy_subgroup_eq [Fintype G] (A : Finset G) (K : AddSubgroup G) :
    let Kfin : Finset G := (K : Set G).toFinset
    additiveEnergy A Kfin = Kfin.card * ∑ a ∈ A, (A.filter (fun a' => a' - a ∈ K)).card := by
  intro Kfin
  rw [additiveEnergy_eq_card_quadruples]
  let Triples : Finset (G × (G × G)) :=
    (A ×ˢ (A ×ˢ Kfin)).filter (fun t => t.2.1 - t.1 ∈ K)
  have hbij : (((A ×ˢ Kfin) ×ˢ (A ×ˢ Kfin)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card =
      Triples.card := by
    apply Finset.card_bij (fun p _ => (p.2.1, (p.1.1, p.1.2)))
    · intro p hp
      simp only [Triples, Kfin, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset,
        SetLike.mem_coe] at hp ⊢
      refine ⟨⟨hp.1.2.1, hp.1.1.1, hp.1.1.2⟩, ?_⟩
      have hsub : p.1.1 - p.2.1 = p.2.2 - p.1.2 :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm p.2.2, hp.2])
      rw [hsub]
      exact K.sub_mem hp.1.2.2 hp.1.1.2
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter] at hp₁ hp₂
      simp only [Prod.mk.injEq] at h
      obtain ⟨h21, h11, h12⟩ := h
      have h22 : p₁.2.2 = p₂.2.2 := by
        have h1 : p₁.2.1 + p₁.2.2 = p₂.2.1 + p₂.2.2 := by
          rw [← hp₁.2, ← hp₂.2, h11, h12]
        rw [h21] at h1
        exact add_left_cancel h1
      ext <;> simp [h11, h12, h21, h22]
    · intro t ht
      simp only [Triples, Kfin, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset,
        SetLike.mem_coe] at ht ⊢
      refine ⟨((t.2.1, t.2.2), (t.1, (t.2.1 - t.1) + t.2.2)), ?_, by simp⟩
      refine ⟨⟨⟨ht.1.2.1, ht.1.2.2⟩, ⟨ht.1.1, K.add_mem ht.2 ht.1.2.2⟩⟩, ?_⟩
      dsimp only
      abel
  rw [hbij]
  rw [Finset.card_eq_sum_card_fiberwise (t := A) (f := Prod.fst)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [mul_comm, ← Finset.card_product]
    apply Finset.card_bij (fun t _ => t.2)
    · intro t ht
      simp only [Triples, Finset.mem_filter, Finset.mem_product] at ht ⊢
      exact ⟨⟨ht.1.1.2.1, ht.2 ▸ ht.1.2⟩, ht.1.1.2.2⟩
    · intro t₁ ht₁ t₂ ht₂ h
      simp only [Finset.mem_filter] at ht₁ ht₂
      exact Prod.ext (ht₁.2.trans ht₂.2.symm) h
    · intro q hq
      simp only [Triples, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨(a, q), ⟨⟨⟨ha, ⟨hq.1.1, hq.2⟩⟩, hq.1.2⟩, rfl⟩, rfl⟩
  · intro t ht
    simp only [Triples, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht
    exact ht.1.1

/-- Subgroup energy Markov extraction: high additive energy with a subgroup `K`
yields a dense subset `A' ⊆ A` with small `A' + K`. -/
theorem coset_markov_of_subgroup_energy [Fintype G]
    (A : Finset G) (K : AddSubgroup G) {η_K : ℝ} (hAne : A.Nonempty) (hη : 0 < η_K)
    (henergy :
      let Kfin : Finset G := (K : Set G).toFinset
      η_K * (A.card : ℝ) * (Kfin.card : ℝ) ^ 2 ≤ (additiveEnergy A Kfin : ℝ)) :
    let Kfin : Finset G := (K : Set G).toFinset
    ∃ A' : Finset G, A' ⊆ A ∧ A'.Nonempty ∧
      (η_K / 2) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' + Kfin).card : ℝ) ≤ (2 / η_K) * (A'.card : ℝ) := by
  intro Kfin
  have hKne : Kfin.Nonempty := ⟨0, Set.mem_toFinset.mpr K.zero_mem⟩
  have hK_pos : (0 : ℝ) < (Kfin.card : ℝ) := Nat.cast_pos.mpr hKne.card_pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  let cosetCount : G → ℕ := fun a => (A.filter (fun a' => a' - a ∈ K)).card
  have hcoset_le : ∀ a : G, cosetCount a ≤ Kfin.card := by
    intro a
    apply Finset.card_le_card_of_injOn (fun a' => a' - a)
    · intro a' ha'
      simp only [Finset.mem_filter, Kfin, Set.mem_toFinset, SetLike.mem_coe] at ha' ⊢
      exact ha'.2
    · intro x _ y _ h
      exact sub_left_inj.mp h
  have hcoset_inv : ∀ a₁ a₂ : G, a₁ - a₂ ∈ K → cosetCount a₁ = cosetCount a₂ := by
    intro a₁ a₂ hdiff
    unfold cosetCount
    congr 1; ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hx1⟩
      refine ⟨hx, ?_⟩
      have : x - a₂ = (x - a₁) + (a₁ - a₂) := by abel
      rw [this]
      exact K.add_mem hx1 hdiff
    · rintro ⟨hx, hx2⟩
      refine ⟨hx, ?_⟩
      have : x - a₁ = (x - a₂) - (a₁ - a₂) := by abel
      rw [this]
      exact K.sub_mem hx2 hdiff
  have hsum_lb : η_K * (A.card : ℝ) * (Kfin.card : ℝ) ≤ ∑ a ∈ A, (cosetCount a : ℝ) := by
    have hE_eq : (additiveEnergy A Kfin : ℝ) =
        (Kfin.card : ℝ) * ∑ a ∈ A, (cosetCount a : ℝ) := by
      exact_mod_cast additiveEnergy_subgroup_eq A K
    have hmul : (Kfin.card : ℝ) * (η_K * (A.card : ℝ) * (Kfin.card : ℝ)) ≤
        (Kfin.card : ℝ) * ∑ a ∈ A, (cosetCount a : ℝ) := by
      rw [← hE_eq]
      calc (Kfin.card : ℝ) * (η_K * (A.card : ℝ) * (Kfin.card : ℝ))
          = η_K * (A.card : ℝ) * (Kfin.card : ℝ) ^ 2 := by ring
        _ ≤ (additiveEnergy A Kfin : ℝ) := henergy
    exact le_of_mul_le_mul_left hmul hK_pos
  let A' : Finset G := A.filter (fun a => (η_K / 2) * (Kfin.card : ℝ) ≤ (cosetCount a : ℝ))
  let A_low : Finset G := A.filter (fun a => ¬((η_K / 2) * (Kfin.card : ℝ) ≤ (cosetCount a : ℝ)))
  have hsplit : ∑ a ∈ A, (cosetCount a : ℝ) =
      (∑ a ∈ A', (cosetCount a : ℝ)) + ∑ a ∈ A_low, (cosetCount a : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not A _ (fun a => (cosetCount a : ℝ))).symm
  have hhi : ∑ a ∈ A', (cosetCount a : ℝ) ≤ (A'.card : ℝ) * (Kfin.card : ℝ) := by
    calc ∑ a ∈ A', (cosetCount a : ℝ)
        ≤ ∑ _a ∈ A', (Kfin.card : ℝ) := by
          apply Finset.sum_le_sum; intro a _; exact_mod_cast hcoset_le a
      _ = (A'.card : ℝ) * (Kfin.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlo : ∑ a ∈ A_low, (cosetCount a : ℝ) ≤ (A.card : ℝ) * ((η_K / 2) * (Kfin.card : ℝ)) := by
    have hcard_le : (A_low.card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc ∑ a ∈ A_low, (cosetCount a : ℝ)
        ≤ ∑ _a ∈ A_low, (η_K / 2) * (Kfin.card : ℝ) := by
          apply Finset.sum_le_sum
          intro a ha
          simp only [A_low, Finset.mem_filter, not_le] at ha
          exact le_of_lt ha.2
      _ = (A_low.card : ℝ) * ((η_K / 2) * (Kfin.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * ((η_K / 2) * (Kfin.card : ℝ)) := by
          have : 0 ≤ (η_K / 2) * (Kfin.card : ℝ) := by positivity
          gcongr
  have hA'_sz : (η_K / 2) * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    have hmul : (Kfin.card : ℝ) * ((η_K / 2) * (A.card : ℝ)) ≤
        (Kfin.card : ℝ) * (A'.card : ℝ) := by
      linarith only [hsum_lb, hsplit, hhi, hlo]
    exact le_of_mul_le_mul_left hmul hK_pos
  have hA'_ne : A'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : (A'.card : ℝ) = 0 := by simp [hemp]
    have hpos : (0 : ℝ) < (η_K / 2) * (A.card : ℝ) := by positivity
    linarith only [hA'_sz, this, hpos]
  let Pairs : Finset (G × G) := (A' ×ˢ (A' + Kfin)).filter (fun p => p.2 - p.1 ∈ K)
  have hPairs_left : Pairs.card = A'.card * Kfin.card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := A') (f := Prod.fst)]
    · rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.card_bij (fun p _ => p.2 - a)
      · intro p hp
        simp only [Pairs, Kfin, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset,
          SetLike.mem_coe] at hp ⊢
        exact hp.2 ▸ hp.1.2
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) (sub_left_inj.mp h)
      · intro k hk
        simp only [Pairs, Kfin, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset,
          SetLike.mem_coe] at hk ⊢
        refine ⟨(a, a + k), ⟨⟨⟨ha, Finset.add_mem_add ha (Set.mem_toFinset.mpr hk)⟩, ?_⟩, rfl⟩,
          add_sub_cancel_left a k⟩
        simpa using hk
    · intro p hp
      simp only [Pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
  have hPairs_right : ((A' + Kfin).card : ℝ) * ((η_K / 2) * (Kfin.card : ℝ)) ≤ (Pairs.card : ℝ) := by
    have hfib : Pairs.card =
        ∑ x ∈ A' + Kfin, (A'.filter (fun a => x - a ∈ K)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (t := A' + Kfin) (f := Prod.snd)]
      · apply Finset.sum_congr rfl
        intro x hx
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp
          simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨hp.1.1.1, hp.2 ▸ hp.1.2⟩
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
        · intro a ha
          simp only [Pairs, Finset.mem_filter, Finset.mem_product] at ha ⊢
          exact ⟨(a, x), ⟨⟨⟨ha.1, hx⟩, ha.2⟩, rfl⟩, rfl⟩
      · intro p hp
        simp only [Pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.2
    have hfib_r : (Pairs.card : ℝ) =
        ∑ x ∈ A' + Kfin, ((A'.filter (fun a => x - a ∈ K)).card : ℝ) := by exact_mod_cast hfib
    rw [hfib_r]
    calc ((A' + Kfin).card : ℝ) * ((η_K / 2) * (Kfin.card : ℝ))
        = ∑ _x ∈ A' + Kfin, (η_K / 2) * (Kfin.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ A' + Kfin, ((A'.filter (fun a => x - a ∈ K)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
          rcases Finset.mem_add.mp hx with ⟨a₀, ha₀, k₀, hk₀, rfl⟩
          have hk₀K : k₀ ∈ K := Set.mem_toFinset.mp hk₀
          have ha₀_spec := (Finset.mem_filter.mp ha₀).2
          have hsub_fib : A.filter (fun a => a - a₀ ∈ K) ⊆
              A'.filter (fun a => (a₀ + k₀) - a ∈ K) := by
            intro a ha
            simp only [A', Finset.mem_filter] at ha ⊢
            refine ⟨⟨ha.1, ?_⟩, ?_⟩
            · rw [hcoset_inv a a₀ ha.2]; exact ha₀_spec
            · have : (a₀ + k₀) - a = k₀ - (a - a₀) := by abel
              rw [this]
              exact K.sub_mem hk₀K ha.2
          have hcard_fib : (cosetCount a₀ : ℝ) ≤
              ((A'.filter (fun a => (a₀ + k₀) - a ∈ K)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_fib
          exact le_trans ha₀_spec hcard_fib
  have hAK_le : ((A' + Kfin).card : ℝ) ≤ (2 / η_K) * (A'.card : ℝ) := by
    have hPairs_r : (Pairs.card : ℝ) = (A'.card : ℝ) * (Kfin.card : ℝ) := by
      exact_mod_cast hPairs_left
    rw [hPairs_r] at hPairs_right
    have h1 : ((A' + Kfin).card : ℝ) * (η_K / 2) ≤ (A'.card : ℝ) := by
      have hmul : (Kfin.card : ℝ) * (((A' + Kfin).card : ℝ) * (η_K / 2)) ≤
          (Kfin.card : ℝ) * (A'.card : ℝ) := by
        linarith only [hPairs_right]
      exact le_of_mul_le_mul_left hmul hK_pos
    have hpos : (0 : ℝ) < η_K / 2 := by positivity
    have hdiv : ((A' + Kfin).card : ℝ) ≤ (A'.card : ℝ) / (η_K / 2) :=
      (le_div_iff₀ hpos).mpr h1
    have hrw : (A'.card : ℝ) / (η_K / 2) = (2 / η_K) * (A'.card : ℝ) := by field_simp
    linarith only [hdiv, hrw]
  exact ⟨A', Finset.filter_subset _ _, hA'_ne, hA'_sz, hAK_le⟩

/-- **Exact `θ`-Cancelling Coset Pullback (Section 3, Lemma `lem:dyadic-popular`, backward step)**:
Given a uniform dyadic bucket `B_next ⊆ B_cur - B_cur` with `diffRep B_cur d ≥ θ * |B_cur|` for all
`d ∈ B_next` and `|B_next| ≥ (κ' / (2 * θ)) * |B_cur|`, any coset concentration
`|B_next ∩ (z_* + K)| ≥ γ_* * |B_next|` pulls back to `B_cur` with `θ` cancelling identically:
`∃ z_cur, |B_cur ∩ (z_cur + K)| ≥ (γ_* * κ' / 2) * |B_cur|`.
This cleanly refutes the naive `A = H₁ ∪ (H₃ + H₂), B₀ = H₂` obstruction where iterating in
`A - A` instead of `B_cur - B_cur` loses control of `B₀`. -/
theorem coset_pullback_of_dyadic_bucket
    (B_cur B_next : Finset G) (K : AddSubgroup G) (z_star : G)
    {θ κ' γ_star : ℝ} (hBne : B_cur.Nonempty) (hθ : 0 < θ) (hγ : 0 ≤ γ_star)
    (_hsub : B_next ⊆ B_cur - B_cur)
    (hrep : ∀ d ∈ B_next, θ * (B_cur.card : ℝ) ≤ (diffRep B_cur d : ℝ))
    (hnext_sz : (κ' / (2 * θ)) * (B_cur.card : ℝ) ≤ (B_next.card : ℝ))
    (hcoset : γ_star * (B_next.card : ℝ) ≤
      ((B_next.filter (fun d => d - z_star ∈ K)).card : ℝ)) :
    ∃ z_cur : G,
      (γ_star * κ' / 2) * (B_cur.card : ℝ) ≤
        ((B_cur.filter (fun b => b - z_cur ∈ K)).card : ℝ) := by
  let S : Finset G := B_next.filter (fun d => d - z_star ∈ K)
  let P : Finset (G × G) := (B_cur ×ˢ B_cur).filter (fun p => p.1 - p.2 ∈ S)
  have hP_diff : P.card = ∑ d ∈ S, diffRep B_cur d := by
    rw [Finset.card_eq_sum_card_fiberwise (t := S) (f := fun p => p.1 - p.2)]
    · apply Finset.sum_congr rfl
      intro d hd
      unfold diffRep
      congr 1; ext p
      simp only [P, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro hp; exact ⟨hp.1.1, hp.2⟩
      · intro hp; exact ⟨⟨hp.1, hp.2.symm ▸ hd⟩, hp.2⟩
    · intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_filter] at hp
      exact hp.2
  have hP_lb : (γ_star * κ' / 2) * (B_cur.card : ℝ) ^ 2 ≤ (P.card : ℝ) := by
    have hP_r : (P.card : ℝ) = ∑ d ∈ S, (diffRep B_cur d : ℝ) := by exact_mod_cast hP_diff
    have h1 : (S.card : ℝ) * (θ * (B_cur.card : ℝ)) ≤ (P.card : ℝ) := by
      rw [hP_r, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro d hd
      exact hrep d (Finset.mem_filter.mp hd).1
    have h2 : γ_star * (B_next.card : ℝ) * (θ * (B_cur.card : ℝ)) ≤
        (S.card : ℝ) * (θ * (B_cur.card : ℝ)) := by
      have hnn : 0 ≤ θ * (B_cur.card : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right hcoset hnn
    have h3 : γ_star * ((κ' / (2 * θ)) * (B_cur.card : ℝ)) * (θ * (B_cur.card : ℝ)) ≤
        γ_star * (B_next.card : ℝ) * (θ * (B_cur.card : ℝ)) := by
      have hnn1 : 0 ≤ γ_star := hγ
      have hnn2 : 0 ≤ θ * (B_cur.card : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnext_sz hnn1) hnn2
    have h4 : γ_star * ((κ' / (2 * θ)) * (B_cur.card : ℝ)) * (θ * (B_cur.card : ℝ)) =
        (γ_star * κ' / 2) * (B_cur.card : ℝ) ^ 2 := by
      field_simp
    linarith only [h1, h2, h3, h4]
  have hP_fib : P.card = ∑ b₂ ∈ B_cur, (B_cur.filter (fun b₁ => b₁ - b₂ ∈ S)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := B_cur) (f := Prod.snd)]
    · apply Finset.sum_congr rfl
      intro b₂ hb₂
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨hp.1.1.1, hp.2 ▸ hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      · intro b₁ hb₁
        simp only [P, Finset.mem_filter, Finset.mem_product] at hb₁ ⊢
        exact ⟨(b₁, b₂), ⟨⟨⟨hb₁.1, hb₂⟩, hb₁.2⟩, rfl⟩, rfl⟩
    · intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.2
  have hsum_ub : (P.card : ℝ) ≤
      ∑ b₂ ∈ B_cur, ((B_cur.filter (fun b₁ => b₁ - (b₂ + z_star) ∈ K)).card : ℝ) := by
    have hP_r : (P.card : ℝ) =
        ∑ b₂ ∈ B_cur, ((B_cur.filter (fun b₁ => b₁ - b₂ ∈ S)).card : ℝ) := by
      exact_mod_cast hP_fib
    rw [hP_r]
    apply Finset.sum_le_sum
    intro b₂ _hb₂
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro b₁ hb₁
    simp only [S, Finset.mem_filter] at hb₁ ⊢
    refine ⟨hb₁.1, ?_⟩
    have : b₁ - (b₂ + z_star) = (b₁ - b₂) - z_star := by abel
    rw [this]
    exact hb₁.2.2
  have havg : (B_cur.card : ℝ) * ((γ_star * κ' / 2) * (B_cur.card : ℝ)) ≤
      ∑ b₂ ∈ B_cur, ((B_cur.filter (fun b₁ => b₁ - (b₂ + z_star) ∈ K)).card : ℝ) := by
    calc (B_cur.card : ℝ) * ((γ_star * κ' / 2) * (B_cur.card : ℝ))
        = (γ_star * κ' / 2) * (B_cur.card : ℝ) ^ 2 := by ring
      _ ≤ (P.card : ℝ) := hP_lb
      _ ≤ ∑ b₂ ∈ B_cur, ((B_cur.filter (fun b₁ => b₁ - (b₂ + z_star) ∈ K)).card : ℝ) := hsum_ub
  obtain ⟨b₂, _hb₂, hb₂_ge⟩ := exists_ge_of_card_mul_le_sum B_cur hBne
    (fun b₂ => ((B_cur.filter (fun b₁ => b₁ - (b₂ + z_star) ∈ K)).card : ℝ)) havg
  exact ⟨b₂ + z_star, hb₂_ge⟩

end EnergyTransferAndCosets

section AsymmetricBSGPFRTorsion

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma diffRep_le_card (A : Finset G) (d : G) : diffRep A d ≤ A.card := by
  unfold diffRep
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.2
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := by
      have e1 : p₁.1 = d + p₁.2 := eq_add_of_sub_eq hp₁.2
      have e2 : p₂.1 = d + p₂.2 := eq_add_of_sub_eq hp₂.2
      rw [e1, e2, h]
    exact Prod.ext h1 h

private lemma diffRep_eq_zero_of_not_mem_sub {A : Finset G} {d : G} (hd : d ∉ A - A) :
    diffRep A d = 0 := by
  unfold diffRep
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hsub
  apply hd
  rw [Finset.mem_product] at hp
  rw [← hsub]
  exact Finset.sub_mem_sub hp.1 hp.2

private lemma sum_diffRep_eq_card_sq (B : Finset G) :
    ∑ d ∈ B - B, diffRep B d = B.card ^ 2 := by
  rw [sq, ← Finset.card_product]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (t := B - B) (f := fun p => p.1 - p.2)]
  · apply Finset.sum_congr rfl
    intro d _hd
    rfl
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp
    exact Finset.sub_mem_sub hp.1 hp.2

private lemma additiveEnergy_eq_sum_diff_rep_right (A B : Finset G) :
    additiveEnergy A B = ∑ d ∈ B - B, diffRep A d * diffRep B d := by
  rw [additiveEnergy_eq_sum_diff_rep]
  trans ∑ d ∈ (A - A) ∩ (B - B), diffRep A d * diffRep B d
  · symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro d hd hnot
    have hdB : d ∉ B - B := fun h => hnot (Finset.mem_inter.mpr ⟨hd, h⟩)
    simp [diffRep_eq_zero_of_not_mem_sub hdB]
  · apply Finset.sum_subset Finset.inter_subset_right
    intro d hd hnot
    have hdA : d ∉ A - A := fun h => hnot (Finset.mem_inter.mpr ⟨h, hd⟩)
    simp [diffRep_eq_zero_of_not_mem_sub hdA]

private lemma diffRep_image_sub_right (B : Finset G) (z d : G) :
    diffRep (B.image (fun b => b - z)) d = diffRep B d := by
  unfold diffRep
  apply Finset.card_bij (fun p _ => (p.1 + z, p.2 + z))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    rcases hp.1.1 with ⟨b₁, hb₁, h1⟩
    rcases hp.1.2 with ⟨b₂, hb₂, h2⟩
    refine ⟨⟨by rw [← h1]; simpa using hb₁, by rw [← h2]; simpa using hb₂⟩, ?_⟩
    have heq : (p.1 + z) - (p.2 + z) = p.1 - p.2 := by abel
    rw [heq, hp.2]
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
    refine ⟨(q.1 - z, q.2 - z), ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, ?_⟩,
      Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)⟩
    have heq : (q.1 - z) - (q.2 - z) = q.1 - q.2 := by abel
    rw [heq, hq.2]

private lemma additiveEnergy_image_sub_right (A B : Finset G) (z : G) :
    additiveEnergy A (B.image (fun b => b - z)) = additiveEnergy A B := by
  rw [additiveEnergy_eq_sum_diff_rep, additiveEnergy_eq_sum_diff_rep]
  apply Finset.sum_congr rfl
  intro d _hd
  rw [diffRep_image_sub_right]

private lemma additiveEnergy_mono_right (A : Finset G) {B₁ B₂ : Finset G} (h : B₁ ⊆ B₂) :
    additiveEnergy A B₁ ≤ additiveEnergy A B₂ := by
  rw [additiveEnergy_eq_card_quadruples, additiveEnergy_eq_card_quadruples]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1, h hp.1.1.2⟩, ⟨hp.1.2.1, h hp.1.2.2⟩⟩, hp.2⟩

/-- **Dyadic-Bucket Popular-Difference Iteration Step (Section 3, Lemma `lem:dyadic-popular`)**:
Given `E(A, B_cur) ≥ κ |A| |B_cur|^2`, extracts a nonempty popular difference subset
`B_next ⊆ B_cur - B_cur` lying in a single uniform dyadic bucket
`θ * |B_cur| ≤ diffRep B_cur d ≤ 2 * θ * |B_cur|` (`θ > 0`), with:
* popular `A`-difference multiplicity `diffRep A d ≥ (κ / 2) |A|` for all `d ∈ B_next`,
* cardinality lower bound `|B_next| ≥ (κ' / (2 * θ)) |B_cur|` where `κ' = κ / (2 L)`,
* dense difference-graph edge count `≥ κ' |B_cur|^2`, and
* Cauchy-Schwarz energy transfer `E(A, B_next) ≥ (κ^2 / 4) |A| |B_next|^2`. -/
theorem dyadic_popular_difference_step [Fintype G]
    (A B_cur : Finset G) {κ : ℝ} (hAne : A.Nonempty) (hBne : B_cur.Nonempty) (hκ : 0 < κ)
    (henergy : κ * (A.card : ℝ) * (B_cur.card : ℝ) ^ 2 ≤ (additiveEnergy A B_cur : ℝ)) :
    let L : ℕ := Nat.log 2 (Fintype.card G) + 1
    let κ' : ℝ := κ / (2 * (L : ℝ))
    ∃ (B_next : Finset G) (θ : ℝ),
      B_next ⊆ B_cur - B_cur ∧
      B_next.Nonempty ∧
      0 < θ ∧
      (∀ d ∈ B_next, (κ / 2) * (A.card : ℝ) ≤ (diffRep A d : ℝ)) ∧
      (∀ d ∈ B_next, θ * (B_cur.card : ℝ) ≤ (diffRep B_cur d : ℝ)) ∧
      (∀ d ∈ B_next, (diffRep B_cur d : ℝ) ≤ 2 * θ * (B_cur.card : ℝ)) ∧
      (κ' / (2 * θ)) * (B_cur.card : ℝ) ≤ (B_next.card : ℝ) ∧
      κ' * (B_cur.card : ℝ) ^ 2 ≤
        (((B_cur ×ˢ B_cur).filter (fun p => p.1 - p.2 ∈ B_next)).card : ℝ) ∧
      (κ ^ 2 / 4) * (A.card : ℝ) * (B_next.card : ℝ) ^ 2 ≤ (additiveEnergy A B_next : ℝ) := by
  intro L κ'
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hB_pos : (0 : ℝ) < (B_cur.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hL_pos : 0 < L := Nat.succ_pos _
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  let D : Finset G :=
    (B_cur - B_cur).filter (fun d => (κ / 2) * (A.card : ℝ) ≤ (diffRep A d : ℝ))
  let D_low : Finset G :=
    (B_cur - B_cur).filter (fun d => ¬((κ / 2) * (A.card : ℝ) ≤ (diffRep A d : ℝ)))
  have hE_split : (additiveEnergy A B_cur : ℝ) =
      (∑ d ∈ D, (diffRep A d : ℝ) * (diffRep B_cur d : ℝ)) +
      ∑ d ∈ D_low, (diffRep A d : ℝ) * (diffRep B_cur d : ℝ) := by
    have hE : (additiveEnergy A B_cur : ℝ) =
        ∑ d ∈ B_cur - B_cur, (diffRep A d : ℝ) * (diffRep B_cur d : ℝ) := by
      exact_mod_cast additiveEnergy_eq_sum_diff_rep_right A B_cur
    rw [hE]
    exact (Finset.sum_filter_add_sum_filter_not (B_cur - B_cur) _ _).symm
  have hhi : ∑ d ∈ D, (diffRep A d : ℝ) * (diffRep B_cur d : ℝ) ≤
      (A.card : ℝ) * ∑ d ∈ D, (diffRep B_cur d : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _hd
    have hle : (diffRep A d : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast diffRep_le_card A d
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  have hlo : ∑ d ∈ D_low, (diffRep A d : ℝ) * (diffRep B_cur d : ℝ) ≤
      (κ / 2) * (A.card : ℝ) * (B_cur.card : ℝ) ^ 2 := by
    have hsumB : (∑ d ∈ B_cur - B_cur, (diffRep B_cur d : ℝ)) = (B_cur.card : ℝ) ^ 2 := by
      exact_mod_cast sum_diffRep_eq_card_sq B_cur
    have hsub : ∑ d ∈ D_low, (diffRep B_cur d : ℝ) ≤ (B_cur.card : ℝ) ^ 2 := by
      rw [← hsumB]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro _ _ _; positivity
    calc ∑ d ∈ D_low, (diffRep A d : ℝ) * (diffRep B_cur d : ℝ)
        ≤ ∑ d ∈ D_low, ((κ / 2) * (A.card : ℝ)) * (diffRep B_cur d : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          simp only [D_low, Finset.mem_filter, not_le] at hd
          exact mul_le_mul_of_nonneg_right (le_of_lt hd.2) (Nat.cast_nonneg _)
      _ = ((κ / 2) * (A.card : ℝ)) * ∑ d ∈ D_low, (diffRep B_cur d : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((κ / 2) * (A.card : ℝ)) * (B_cur.card : ℝ) ^ 2 := by
          have : 0 ≤ (κ / 2) * (A.card : ℝ) := by positivity
          gcongr
  have hD_mass : (κ / 2) * (B_cur.card : ℝ) ^ 2 ≤ ∑ d ∈ D, (diffRep B_cur d : ℝ) := by
    have hmul : (A.card : ℝ) * ((κ / 2) * (B_cur.card : ℝ) ^ 2) ≤
        (A.card : ℝ) * ∑ d ∈ D, (diffRep B_cur d : ℝ) := by
      linarith only [henergy, hE_split, hhi, hlo]
    exact le_of_mul_le_mul_left hmul hA_pos
  let D_pos : Finset G := D.filter (fun d => 0 < diffRep B_cur d)
  have hD_pos_eq : ∑ d ∈ D, (diffRep B_cur d : ℝ) = ∑ d ∈ D_pos, (diffRep B_cur d : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have h0 : diffRep B_cur d = 0 := by
      by_contra hne
      apply hnot
      exact Finset.mem_filter.mpr ⟨hd, Nat.pos_of_ne_zero hne⟩
    simp [h0]
  let Bucket : ℕ → Finset G := fun t => D_pos.filter (fun d => Nat.log 2 (diffRep B_cur d) = t)
  have hdyadic_sum : ∑ t ∈ Finset.range L, ∑ d ∈ Bucket t, (diffRep B_cur d : ℝ) =
      ∑ d ∈ D_pos, (diffRep B_cur d : ℝ) := by
    apply Finset.sum_fiberwise_of_maps_to
    intro d _hd
    rw [Finset.mem_range]
    have hle1 : diffRep B_cur d ≤ B_cur.card := diffRep_le_card B_cur d
    have hle2 : B_cur.card ≤ Fintype.card G := Finset.card_le_univ B_cur
    exact Nat.lt_succ_of_le (Nat.log_mono_right (le_trans hle1 hle2))
  have havg : ((Finset.range L).card : ℝ) * (κ' * (B_cur.card : ℝ) ^ 2) ≤
      ∑ t ∈ Finset.range L, ∑ d ∈ Bucket t, (diffRep B_cur d : ℝ) := by
    rw [hdyadic_sum, ← hD_pos_eq, Finset.card_range]
    have hlhs : (L : ℝ) * (κ' * (B_cur.card : ℝ) ^ 2) = (κ / 2) * (B_cur.card : ℝ) ^ 2 := by
      simp only [κ']
      field_simp
    linarith only [hD_mass, hlhs]
  have hrange_ne : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr hL_pos⟩
  obtain ⟨t, _ht, ht_ge⟩ := exists_ge_of_card_mul_le_sum (Finset.range L) hrange_ne
    (fun t => ∑ d ∈ Bucket t, (diffRep B_cur d : ℝ)) havg
  let B_next : Finset G := Bucket t
  let θ : ℝ := ((2 : ℝ) ^ t) / (B_cur.card : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hBnext_sub : B_next ⊆ B_cur - B_cur :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hA_rep : ∀ d ∈ B_next, (κ / 2) * (A.card : ℝ) ≤ (diffRep A d : ℝ) := by
    intro d hd
    have hdD : d ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    exact (Finset.mem_filter.mp hdD).2
  have hB_rep_lb : ∀ d ∈ B_next, θ * (B_cur.card : ℝ) ≤ (diffRep B_cur d : ℝ) := by
    intro d hd
    simp only [B_next, Bucket, D_pos, Finset.mem_filter] at hd
    have hpow : 2 ^ t ≤ diffRep B_cur d := by
      rw [← hd.2]
      exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hd.1.2)
    have hpow_r : (2 : ℝ) ^ t ≤ (diffRep B_cur d : ℝ) := by exact_mod_cast hpow
    have hθmul : θ * (B_cur.card : ℝ) = (2 : ℝ) ^ t := by simp only [θ]; field_simp
    linarith only [hpow_r, hθmul]
  have hB_rep_ub : ∀ d ∈ B_next, (diffRep B_cur d : ℝ) ≤ 2 * θ * (B_cur.card : ℝ) := by
    intro d hd
    simp only [B_next, Bucket, D_pos, Finset.mem_filter] at hd
    have hlt : diffRep B_cur d < 2 ^ (t + 1) := by
      rw [← hd.2]
      exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (diffRep B_cur d)
    have hle_r : (diffRep B_cur d : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by exact_mod_cast le_of_lt hlt
    have hθmul : 2 * θ * (B_cur.card : ℝ) = (2 : ℝ) ^ (t + 1) := by
      simp only [θ, pow_succ]
      field_simp
    linarith only [hle_r, hθmul]
  have hnext_sz : (κ' / (2 * θ)) * (B_cur.card : ℝ) ≤ (B_next.card : ℝ) := by
    have hub : ∑ d ∈ B_next, (diffRep B_cur d : ℝ) ≤
        (B_next.card : ℝ) * (2 * θ * (B_cur.card : ℝ)) := by
      calc ∑ d ∈ B_next, (diffRep B_cur d : ℝ)
          ≤ ∑ _d ∈ B_next, 2 * θ * (B_cur.card : ℝ) := Finset.sum_le_sum hB_rep_ub
        _ = (B_next.card : ℝ) * (2 * θ * (B_cur.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : (2 * θ * (B_cur.card : ℝ)) * ((κ' / (2 * θ)) * (B_cur.card : ℝ)) ≤
        (2 * θ * (B_cur.card : ℝ)) * (B_next.card : ℝ) := by
      have hlhs : (2 * θ * (B_cur.card : ℝ)) * ((κ' / (2 * θ)) * (B_cur.card : ℝ)) =
          κ' * (B_cur.card : ℝ) ^ 2 := by field_simp
      linarith only [ht_ge, hub, hlhs]
    have hden_pos : 0 < 2 * θ * (B_cur.card : ℝ) := by positivity
    exact le_of_mul_le_mul_left hmul hden_pos
  have hnext_ne : B_next.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (B_next.card : ℝ) = 0 := by simp [hemp]
    have hpos : (0 : ℝ) < (κ' / (2 * θ)) * (B_cur.card : ℝ) := by positivity
    linarith only [hnext_sz, h0, hpos]
  have hedge_eq : ∑ d ∈ B_next, diffRep B_cur d =
      ((B_cur ×ˢ B_cur).filter (fun p => p.1 - p.2 ∈ B_next)).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (t := B_next) (f := fun p => p.1 - p.2)]
    · apply Finset.sum_congr rfl
      intro d hd
      unfold diffRep
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · intro hp; exact ⟨hp.1.1, hp.2⟩
      · intro hp; exact ⟨⟨hp.1, hp.2.symm ▸ hd⟩, hp.2⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      exact hp.2
  have hedge : κ' * (B_cur.card : ℝ) ^ 2 ≤
      (((B_cur ×ˢ B_cur).filter (fun p => p.1 - p.2 ∈ B_next)).card : ℝ) := by
    have : (∑ d ∈ B_next, (diffRep B_cur d : ℝ)) =
        (((B_cur ×ˢ B_cur).filter (fun p => p.1 - p.2 ∈ B_next)).card : ℝ) := by
      exact_mod_cast hedge_eq
    linarith only [ht_ge, this]
  have hE_next := energy_of_high_diff_rep A B_next (le_of_lt hκ) hA_rep
  exact ⟨B_next, θ, hBnext_sub, hnext_ne, hθ_pos, hA_rep, hB_rep_lb, hB_rep_ub, hnext_sz,
    hedge, hE_next⟩

private def remExp (j r : ℕ) : ℝ :=
  (2 : ℝ) ^ (j + r + 1) - (2 : ℝ) ^ (j + 1) + 2 * (r : ℝ)

private lemma remExp_nonneg (j r : ℕ) : 0 ≤ remExp j r := by
  unfold remExp
  have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (j + r + 1) := by
    have h1 : j + 1 ≤ j + r + 1 := by omega
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
  have hr : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
  linarith only [hle, hr]

omit [AddCommGroup G] [DecidableEq G] in
private lemma stop_bounds_of_j_lt_J [Fintype G] {ε : ℝ} (hε : 0 < ε)
    (hM_base : (8 : ℝ) ≤ (Fintype.card G : ℝ) ^ (ε / (2 : ℝ) ^ (Nat.ceil (2 / ε) + 4)))
    (hM_log : (2 * ((Nat.log 2 (Fintype.card G) + 1) : ℝ)) ≤
      (Fintype.card G : ℝ) ^ (ε / (2 : ℝ) ^ (Nat.ceil (2 / ε) + 4)))
    {j : ℕ} (hj : j + 1 ≤ Nat.ceil (2 / ε)) :
    let M : ℝ := (Fintype.card G : ℝ)
    let J : ℕ := Nat.ceil (2 / ε)
    let δ₀ : ℝ := ε / (2 : ℝ) ^ (J + 4)
    let L : ℕ := Nat.log 2 (Fintype.card G) + 1
    let κ_cur : ℝ := M ^ (-(((2 : ℝ) ^ (j + 1) - 1) * δ₀))
    let κ' : ℝ := κ_cur / (2 * (L : ℝ))
    M ^ (-(ε / 16)) ≤ κ_cur ∧ κ_cur ≤ 1 ∧ M ^ (-(ε / 8)) ≤ κ' ∧ κ' ≤ 1 := by
  intro M J δ₀ L κ_cur κ'
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hM_gt_one : (1 : ℝ) < M := by
    by_contra hle
    push Not at hle
    have hpow_le : M ^ δ₀ ≤ 1 := by
      calc M ^ δ₀ ≤ (1 : ℝ) ^ δ₀ := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (le_of_lt hδ₀_pos)
        _ = 1 := Real.one_rpow _
    linarith only [hM_base, hpow_le]
  have hM_pos : (0 : ℝ) < M := lt_trans zero_lt_one hM_gt_one
  have hM_ge_one : (1 : ℝ) ≤ M := le_of_lt hM_gt_one
  have hM_log' : 2 * (L : ℝ) ≤ M ^ δ₀ := by
    simpa only [L, M, J, δ₀, Nat.cast_add, Nat.cast_one] using hM_log
  have hκ_ge : M ^ (-(ε / 16)) ≤ κ_cur := by
    apply Real.rpow_le_rpow_of_exponent_le hM_ge_one
    have hpow_le : (2 : ℝ) ^ (j + 1) - 1 ≤ (2 : ℝ) ^ J := by
      have hp : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hj
      linarith only [hp]
    have hprod : ((2 : ℝ) ^ (j + 1) - 1) * δ₀ ≤ (2 : ℝ) ^ J * δ₀ :=
      mul_le_mul_of_nonneg_right hpow_le (le_of_lt hδ₀_pos)
    have heq : (2 : ℝ) ^ J * δ₀ = ε / 16 := by
      have h24 : (2 : ℝ) ^ 4 = 16 := by norm_num
      simp only [δ₀, pow_add, h24]
      field_simp
    linarith only [hprod, heq]
  have hκ_le : κ_cur ≤ 1 := by
    have hnn : 0 ≤ ((2 : ℝ) ^ (j + 1) - 1) * δ₀ := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have : 0 ≤ (2 : ℝ) ^ (j + 1) - 1 := by linarith only [h1]
      positivity
    calc κ_cur ≤ M ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_ge_one (by linarith only [hnn])
      _ = 1 := Real.rpow_zero M
  have h2L_pos : (0 : ℝ) < 2 * (L : ℝ) := by positivity
  have h2L_ge : (1 : ℝ) ≤ 2 * (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.succ_pos _
    linarith only [this]
  have hρ_le : κ' ≤ 1 := (div_le_one h2L_pos).mpr (le_trans hκ_le h2L_ge)
  have hρ_ge : M ^ (-(ε / 8)) ≤ κ' := by
    have h2L_le : (2 * (L : ℝ)) ≤ M ^ (ε / 16) := by
      have hδ_le : δ₀ ≤ ε / 16 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have heq : (2 : ℝ) ^ (J + 4) = (2 : ℝ) ^ J * 16 := by rw [pow_add]; norm_num
        simp only [δ₀, heq]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [h1, hε]
      exact le_trans hM_log' (Real.rpow_le_rpow_of_exponent_le hM_ge_one hδ_le)
    have hκ_nn : 0 ≤ κ_cur := le_of_lt (Real.rpow_pos_of_pos hM_pos _)
    have hdiv : M ^ (-(ε / 16)) / M ^ (ε / 16) ≤ κ_cur / (2 * (L : ℝ)) :=
      div_le_div₀ hκ_nn hκ_ge h2L_pos h2L_le
    have hrw : M ^ (-(ε / 16)) / M ^ (ε / 16) = M ^ (-(ε / 8)) := by
      rw [← Real.rpow_sub hM_pos]; congr 1; ring
    simpa only [κ', hrw] using hdiv
  exact ⟨hκ_ge, hκ_le, hρ_ge, hρ_le⟩

private lemma popular_iteration_induct [Fintype G]
    (A : Finset G) (hAne : A.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hM_base : (8 : ℝ) ≤ (Fintype.card G : ℝ) ^ (ε / (2 : ℝ) ^ (Nat.ceil (2 / ε) + 4)))
    (hM_log : (2 * ((Nat.log 2 (Fintype.card G) + 1) : ℝ)) ≤
      (Fintype.card G : ℝ) ^ (ε / (2 : ℝ) ^ (Nat.ceil (2 / ε) + 4))) :
    let M : ℝ := (Fintype.card G : ℝ)
    let J : ℕ := Nat.ceil (2 / ε)
    let δ₀ : ℝ := ε / (2 : ℝ) ^ (J + 4)
    ∀ (r j : ℕ), j + r + 1 = J →
      ∀ (B_cur : Finset G), B_cur.Nonempty →
        M ^ ((j : ℝ) * (ε / 2)) ≤ (B_cur.card : ℝ) →
        M ^ (-(((2 : ℝ) ^ (j + 1) - 1) * δ₀)) * (A.card : ℝ) * (B_cur.card : ℝ) ^ 2 ≤
          (additiveEnergy A B_cur : ℝ) →
        ∃ (B_star D_star : Finset G) (κ_star ρ_star : ℝ),
          B_star.Nonempty ∧
          M ^ (-(ε / 16)) ≤ κ_star ∧
          κ_star ≤ 1 ∧
          M ^ (-(ε / 8)) ≤ ρ_star ∧
          ρ_star ≤ 1 ∧
          (D_star.card : ℝ) ≤ M ^ (ε / 2) * (B_star.card : ℝ) ∧
          (∀ d ∈ D_star, (κ_star / 2) * (A.card : ℝ) ≤ (diffRep A d : ℝ)) ∧
          ρ_star * (B_star.card : ℝ) ^ 2 ≤
            (((B_star ×ˢ B_star).filter (fun p => p.1 - p.2 ∈ D_star)).card : ℝ) ∧
          (∀ (K : AddSubgroup G) (z_star : G) (γ_star : ℝ), 0 ≤ γ_star →
            γ_star * (B_star.card : ℝ) ≤
              ((B_star.filter (fun b => b - z_star ∈ K)).card : ℝ) →
            ∃ z_cur : G,
              γ_star * M ^ (-(remExp j r * δ₀)) * (B_cur.card : ℝ) ≤
                ((B_cur.filter (fun b => b - z_cur ∈ K)).card : ℝ)) := by
  intro M J δ₀ r
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hM_gt_one : (1 : ℝ) < M := by
    by_contra hle
    push Not at hle
    have hpow_le : M ^ δ₀ ≤ 1 := by
      calc M ^ δ₀ ≤ (1 : ℝ) ^ δ₀ := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (le_of_lt hδ₀_pos)
        _ = 1 := Real.one_rpow _
    linarith only [hM_base, hpow_le]
  have hM_pos : (0 : ℝ) < M := lt_trans zero_lt_one hM_gt_one
  have hM_ge_one : (1 : ℝ) ≤ M := le_of_lt hM_gt_one
  have hJ_eps : (1 : ℝ) ≤ (J : ℝ) * (ε / 2) := by
    have h1 : (2 : ℝ) ≤ (J : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil (2 / ε))
    linarith only [h1]
  let L : ℕ := Nat.log 2 (Fintype.card G) + 1
  have hM_log' : 2 * (L : ℝ) ≤ M ^ δ₀ := by
    simpa only [L, M, J, δ₀, Nat.cast_add, Nat.cast_one] using hM_log
  induction r with
  | zero =>
    intro j hj B_cur hBne hBsz hE
    let κ_cur : ℝ := M ^ (-(((2 : ℝ) ^ (j + 1) - 1) * δ₀))
    have hκ_pos : 0 < κ_cur := Real.rpow_pos_of_pos hM_pos _
    obtain ⟨B_next, _θ, _hsub, _hnext_ne, _hθ, hA_rep, _hB_rep, _hB_rep_ub, _hnext_sz, hedge,
        _hE_next⟩ :=
      dyadic_popular_difference_step A B_cur hAne hBne hκ_pos hE
    obtain ⟨hκ_ge, hκ_le, hρ_ge, hρ_le⟩ :=
      stop_bounds_of_j_lt_J hε hM_base hM_log (by omega : j + 1 ≤ J)
    have hBnext_le : (B_next.card : ℝ) ≤ M ^ (ε / 2) * (B_cur.card : ℝ) := by
      have hcard_le_M : (B_next.card : ℝ) ≤ M := Nat.cast_le.mpr (Finset.card_le_univ B_next)
      have hprod_ge_M : M ≤ M ^ (ε / 2) * (B_cur.card : ℝ) := by
        calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
          _ ≤ M ^ ((J : ℝ) * (ε / 2)) := Real.rpow_le_rpow_of_exponent_le hM_ge_one hJ_eps
          _ = M ^ (ε / 2) * M ^ ((j : ℝ) * (ε / 2)) := by
              rw [← Real.rpow_add hM_pos]; congr 1
              have hj_r : (J : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj.symm
              rw [hj_r]; ring
          _ ≤ M ^ (ε / 2) * (B_cur.card : ℝ) :=
              mul_le_mul_of_nonneg_left hBsz (le_of_lt (Real.rpow_pos_of_pos hM_pos _))
      exact le_trans hcard_le_M hprod_ge_M
    refine ⟨B_cur, B_next, κ_cur, κ_cur / (2 * (L : ℝ)), hBne, hκ_ge, hκ_le, hρ_ge, hρ_le,
      hBnext_le, hA_rep, hedge, ?_⟩
    intro K z_star γ_star _hγ hcoset
    refine ⟨z_star, ?_⟩
    have hrem0 : remExp j 0 = 0 := by simp [remExp]
    simpa [hrem0] using hcoset
  | succ r' ih =>
    intro j hj B_cur hBne hBsz hE
    let κ_cur : ℝ := M ^ (-(((2 : ℝ) ^ (j + 1) - 1) * δ₀))
    have hκ_pos : 0 < κ_cur := Real.rpow_pos_of_pos hM_pos _
    obtain ⟨B_next, θ, hsub, hnext_ne, hθ_pos, hA_rep, hB_rep, _hB_rep_ub, hnext_sz, hedge,
        hE_next⟩ :=
      dyadic_popular_difference_step A B_cur hAne hBne hκ_pos hE
    let κ' : ℝ := κ_cur / (2 * (L : ℝ))
    by_cases hstop : (B_next.card : ℝ) ≤ M ^ (ε / 2) * (B_cur.card : ℝ)
    · obtain ⟨hκ_ge, hκ_le, hρ_ge, hρ_le⟩ :=
        stop_bounds_of_j_lt_J hε hM_base hM_log (by omega : j + 1 ≤ J)
      refine ⟨B_cur, B_next, κ_cur, κ', hBne, hκ_ge, hκ_le, hρ_ge, hρ_le, hstop, hA_rep,
        hedge, ?_⟩
      intro K z_star γ_star hγ hcoset
      refine ⟨z_star, ?_⟩
      have hpow_le_one : M ^ (-(remExp j (r' + 1) * δ₀)) ≤ 1 := by
        have hnn : 0 ≤ remExp j (r' + 1) * δ₀ :=
          mul_nonneg (remExp_nonneg j (r' + 1)) (le_of_lt hδ₀_pos)
        calc M ^ (-(remExp j (r' + 1) * δ₀)) ≤ M ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM_ge_one (by linarith only [hnn])
          _ = 1 := Real.rpow_zero M
      have hle : γ_star * M ^ (-(remExp j (r' + 1) * δ₀)) * (B_cur.card : ℝ) ≤
          γ_star * (B_cur.card : ℝ) := by
        have h1 : γ_star * M ^ (-(remExp j (r' + 1) * δ₀)) ≤ γ_star * 1 :=
          mul_le_mul_of_nonneg_left hpow_le_one hγ
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg B_cur.card)
        linarith only [h2]
      exact le_trans hle hcoset
    · push Not at hstop
      have hBnext_sz : M ^ (((j + 1 : ℕ) : ℝ) * (ε / 2)) ≤ (B_next.card : ℝ) := by
        calc M ^ (((j + 1 : ℕ) : ℝ) * (ε / 2))
            = M ^ (ε / 2) * M ^ ((j : ℝ) * (ε / 2)) := by
              rw [← Real.rpow_add hM_pos]; congr 1; push_cast; ring
          _ ≤ M ^ (ε / 2) * (B_cur.card : ℝ) :=
              mul_le_mul_of_nonneg_left hBsz (le_of_lt (Real.rpow_pos_of_pos hM_pos _))
          _ ≤ (B_next.card : ℝ) := le_of_lt hstop
      have hκ_next_le : M ^ (-(((2 : ℝ) ^ (j + 2) - 1) * δ₀)) ≤ κ_cur ^ 2 / 4 := by
        have h4_le : (4 : ℝ) ≤ M ^ δ₀ := by linarith only [hM_base]
        have hsq : κ_cur ^ 2 = M ^ (-((2 * ((2 : ℝ) ^ (j + 1) - 1)) * δ₀)) := by
          rw [show κ_cur ^ 2 = κ_cur ^ (2 : ℝ) from (Real.rpow_two κ_cur).symm]
          simp only [κ_cur]
          rw [← Real.rpow_mul (le_of_lt hM_pos)]
          congr 1; ring
        have hdiv : M ^ (-((2 * ((2 : ℝ) ^ (j + 1) - 1)) * δ₀)) / M ^ δ₀ ≤ κ_cur ^ 2 / 4 := by
          rw [← hsq]
          exact div_le_div_of_nonneg_left (sq_nonneg κ_cur) (by norm_num) h4_le
        have hrw : M ^ (-((2 * ((2 : ℝ) ^ (j + 1) - 1)) * δ₀)) / M ^ δ₀ =
            M ^ (-(((2 : ℝ) ^ (j + 2) - 1) * δ₀)) := by
          rw [← Real.rpow_sub hM_pos]
          congr 1
          have hp2 : (2 : ℝ) ^ (j + 2) = 2 * (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
          rw [hp2]; ring
        linarith only [hdiv, hrw]
      have hE_next' : M ^ (-(((2 : ℝ) ^ (j + 2) - 1) * δ₀)) * (A.card : ℝ) * (B_next.card : ℝ) ^ 2 ≤
          (additiveEnergy A B_next : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hκ_next_le
          (by positivity : 0 ≤ (A.card : ℝ) * (B_next.card : ℝ) ^ 2)
        linarith only [hmul, hE_next]
      obtain ⟨B_star, D_star, κ_star, ρ_star, hBstar_ne, hκs_ge, hκs_le, hρs_ge, hρs_le,
          hD_sz, hD_rep, hD_edge, hback_next⟩ :=
        ih (j + 1) (by omega) B_next hnext_ne hBnext_sz hE_next'
      refine ⟨B_star, D_star, κ_star, ρ_star, hBstar_ne, hκs_ge, hκs_le, hρs_ge, hρs_le,
        hD_sz, hD_rep, hD_edge, ?_⟩
      intro K z_star γ_star hγ hcoset_star
      obtain ⟨z_next, hz_next⟩ := hback_next K z_star γ_star hγ hcoset_star
      have hγ_next_nn : 0 ≤ γ_star * M ^ (-(remExp (j + 1) r' * δ₀)) :=
        mul_nonneg hγ (le_of_lt (Real.rpow_pos_of_pos hM_pos _))
      obtain ⟨z_cur, hz_cur⟩ := coset_pullback_of_dyadic_bucket B_cur B_next K z_next hBne hθ_pos
        hγ_next_nn hsub hB_rep hnext_sz hz_next
      refine ⟨z_cur, ?_⟩
      have hκ'_half : M ^ (-(((2 : ℝ) ^ (j + 1) + 2) * δ₀)) ≤ κ' / 2 := by
        have h2_le : (2 : ℝ) ≤ M ^ δ₀ := by linarith only [hM_base]
        have h4L_le : (4 * (L : ℝ)) ≤ M ^ (2 * δ₀) := by
          have hmul : (2 : ℝ) * (2 * (L : ℝ)) ≤ M ^ δ₀ * M ^ δ₀ :=
            mul_le_mul h2_le hM_log' (by positivity) (le_of_lt (Real.rpow_pos_of_pos hM_pos _))
          have hpow : M ^ δ₀ * M ^ δ₀ = M ^ (2 * δ₀) := by
            rw [← Real.rpow_add hM_pos]; congr 1; ring
          linarith only [hmul, hpow]
        have hdiv : κ_cur / M ^ (2 * δ₀) ≤ κ_cur / (4 * (L : ℝ)) :=
          div_le_div_of_nonneg_left (le_of_lt hκ_pos) (by positivity) h4L_le
        have hκ'_eq : κ' / 2 = κ_cur / (4 * (L : ℝ)) := by simp only [κ']; ring
        have hpow_eq : κ_cur / M ^ (2 * δ₀) = M ^ (-(((2 : ℝ) ^ (j + 1) + 1) * δ₀)) := by
          simp only [κ_cur]
          rw [← Real.rpow_sub hM_pos]; congr 1; ring
        have hmono : M ^ (-(((2 : ℝ) ^ (j + 1) + 2) * δ₀)) ≤
            M ^ (-(((2 : ℝ) ^ (j + 1) + 1) * δ₀)) :=
          Real.rpow_le_rpow_of_exponent_le hM_ge_one (by linarith only [hδ₀_pos])
        linarith only [hdiv, hκ'_eq, hpow_eq, hmono]
      have hprod_eq : M ^ (-(remExp (j + 1) r' * δ₀)) * M ^ (-(((2 : ℝ) ^ (j + 1) + 2) * δ₀)) =
          M ^ (-(remExp j (r' + 1) * δ₀)) := by
        rw [← Real.rpow_add hM_pos]; congr 1
        simp only [remExp]
        have h1 : (j + 1) + r' + 1 = j + (r' + 1) + 1 := by omega
        have h2 : (2 : ℝ) ^ (j + 1 + 1) = 2 * (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
        rw [h1, h2]; push_cast; ring
      have hstep : γ_star * M ^ (-(remExp j (r' + 1) * δ₀)) * (B_cur.card : ℝ) ≤
          (γ_star * M ^ (-(remExp (j + 1) r' * δ₀)) * κ' / 2) * (B_cur.card : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hκ'_half hγ_next_nn
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg B_cur.card)
        rw [mul_assoc γ_star, hprod_eq] at h2
        have hrw : γ_star * M ^ (-(remExp (j + 1) r' * δ₀)) * (κ' / 2) * (B_cur.card : ℝ) =
            (γ_star * M ^ (-(remExp (j + 1) r' * δ₀)) * κ' / 2) * (B_cur.card : ℝ) := by ring
        linarith only [h2, hrw]
      exact le_trans hstep hz_cur

/-- Explicit polynomial exponent `C_link_torsion p = 3072 * p^3 + 15` (Section 3,
Lemma `lem:asymmetric-bsg-pfr`) for the unconditional characteristic-`p` asymmetric BSG +
torsion-PFR theorem. -/
def C_link_torsion (p : ℕ) : ℝ := 3072 * (p : ℝ) ^ 3 + 15

private lemma drc_to_add_doubling [Fintype G]
    (B_star D_star : Finset G) (hBstar_ne : B_star.Nonempty)
    {ε ρ_star : ℝ} (hε : 0 < ε)
    (hM_base : (8 : ℝ) ≤ (Fintype.card G : ℝ) ^ (ε / (2 : ℝ) ^ (Nat.ceil (2 / ε) + 4)))
    (hρs_ge : (Fintype.card G : ℝ) ^ (-(ε / 8)) ≤ ρ_star) (hρs_le : ρ_star ≤ 1)
    (hD_sz : (D_star.card : ℝ) ≤ (Fintype.card G : ℝ) ^ (ε / 2) * (B_star.card : ℝ))
    (hD_edge : ρ_star * (B_star.card : ℝ) ^ 2 ≤
      (((B_star ×ˢ B_star).filter (fun p => p.1 - p.2 ∈ D_star)).card : ℝ)) :
    let M_G : ℝ := (Fintype.card G : ℝ)
    ∃ x₀ ∈ B_star, ∃ B'_star : Finset G,
      B'_star ⊆ B_star.filter (fun y => x₀ - y ∈ D_star) ∧
      B'_star.Nonempty ∧
      (ρ_star / 2) * (B_star.card : ℝ) ≤ (B'_star.card : ℝ) ∧
      ((B'_star + B'_star).card : ℝ) ≤ M_G ^ (6 * ε) * (B'_star.card : ℝ) := by
  intro M_G
  let J : ℕ := Nat.ceil (2 / ε)
  let δ₀ : ℝ := ε / (2 : ℝ) ^ (J + 4)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hJ_pos : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : (2 / ε : ℝ) ≤ (J : ℝ) := Nat.le_ceil (2 / ε)
    rw [h0] at hle
    have hpos : (0 : ℝ) < 2 / ε := by positivity
    linarith only [hle, hpos])
  have hM_gt_one : (1 : ℝ) < M_G := by
    by_contra hle
    push Not at hle
    have hpow_le : M_G ^ δ₀ ≤ 1 := by
      calc M_G ^ δ₀ ≤ (1 : ℝ) ^ δ₀ := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (le_of_lt hδ₀_pos)
        _ = 1 := Real.one_rpow _
    linarith only [hM_base, hpow_le]
  have hM_pos : (0 : ℝ) < M_G := lt_trans zero_lt_one hM_gt_one
  have hM_ge_one : (1 : ℝ) ≤ M_G := le_of_lt hM_gt_one
  have hρs_pos : 0 < ρ_star := lt_of_lt_of_le (Real.rpow_pos_of_pos hM_pos _) hρs_ge
  obtain ⟨x₀, hx₀, B'_star, hB'_sub, hB'_ne, hB'_sz, hB'_diff⟩ :=
    directed_neighborhood_drc_bsg_doubling B_star D_star hBstar_ne hρs_pos hρs_le hD_edge
  have hBstar_pos : (0 : ℝ) < (B_star.card : ℝ) := Nat.cast_pos.mpr hBstar_ne.card_pos
  have hB'_pos : (0 : ℝ) < (B'_star.card : ℝ) := Nat.cast_pos.mpr hB'_ne.card_pos
  have hD_ratio : (D_star.card : ℝ) / (B_star.card : ℝ) ≤ M_G ^ (ε / 2) :=
    (div_le_iff₀ hBstar_pos).mpr hD_sz
  have hdiff_M : ((B'_star - B'_star).card : ℝ) ≤
      (2 : ℝ) ^ 17 * M_G ^ ((11 / 4 : ℝ) * ε) * (B'_star.card : ℝ) := by
    have hρ6 : M_G ^ (-(3 / 4 : ℝ) * ε) ≤ ρ_star ^ 6 := by
      have h1 : (M_G ^ (-(ε / 8))) ^ 6 ≤ ρ_star ^ 6 := by
        have hnn : 0 ≤ M_G ^ (-(ε / 8)) := le_of_lt (Real.rpow_pos_of_pos hM_pos _)
        gcongr
      have h2 : (M_G ^ (-(ε / 8))) ^ 6 = M_G ^ (-(3 / 4 : ℝ) * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]; congr 1; push_cast; ring
      linarith only [h1, h2]
    have hinv_ρ6 : (2 : ℝ) ^ 17 / ρ_star ^ 6 ≤ (2 : ℝ) ^ 17 * M_G ^ ((3 / 4 : ℝ) * ε) := by
      have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 17)
        (Real.rpow_pos_of_pos hM_pos (-(3 / 4 : ℝ) * ε)) hρ6
      have h2 : (2 : ℝ) ^ 17 / M_G ^ (-(3 / 4 : ℝ) * ε) =
          (2 : ℝ) ^ 17 * M_G ^ ((3 / 4 : ℝ) * ε) := by
        rw [div_eq_mul_inv, show -(3 / 4 : ℝ) * ε = -((3 / 4 : ℝ) * ε) by ring,
          Real.rpow_neg (le_of_lt hM_pos), inv_inv]
      linarith only [h1, h2]
    have hD4 : ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 ≤ M_G ^ (2 * ε) := by
      have h1 : ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 ≤ (M_G ^ (ε / 2)) ^ 4 := by
        have hnn : 0 ≤ (D_star.card : ℝ) / (B_star.card : ℝ) := by positivity
        gcongr
      have h2 : (M_G ^ (ε / 2)) ^ 4 = M_G ^ (2 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]; congr 1; push_cast; ring
      linarith only [h1, h2]
    calc ((B'_star - B'_star).card : ℝ)
        ≤ ((2 : ℝ) ^ 17 / ρ_star ^ 6) * ((D_star.card : ℝ) / (B_star.card : ℝ)) ^ 4 *
            (B'_star.card : ℝ) := hB'_diff
      _ ≤ ((2 : ℝ) ^ 17 * M_G ^ ((3 / 4 : ℝ) * ε)) * M_G ^ (2 * ε) * (B'_star.card : ℝ) := by
          have hmul := mul_le_mul hinv_ρ6 hD4 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hmul (le_of_lt hB'_pos)
      _ = (2 : ℝ) ^ 17 * M_G ^ ((11 / 4 : ℝ) * ε) * (B'_star.card : ℝ) := by
          rw [mul_assoc ((2 : ℝ) ^ 17), ← Real.rpow_add hM_pos,
            show (3 / 4 : ℝ) * ε + 2 * ε = (11 / 4 : ℝ) * ε by ring]
  have h2_34_le : (2 : ℝ) ^ 34 ≤ M_G ^ (ε / 2) := by
    have h16_le : (16 : ℝ) ≤ (2 : ℝ) ^ (J + 3) := by
      have hp : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (J + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [hp]
    have hpow1 : (2 : ℝ) ^ 34 ≤ (8 : ℝ) ^ 16 := by norm_num
    have hpow2 : (8 : ℝ) ^ 16 ≤ (M_G ^ δ₀) ^ 16 := by gcongr
    have hpow3 : (M_G ^ δ₀) ^ 16 = M_G ^ (16 * δ₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]; congr 1; push_cast; ring
    have hpow4 : M_G ^ (16 * δ₀) ≤ M_G ^ (ε / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le hM_ge_one
      have heq : (2 : ℝ) ^ (J + 3) * δ₀ = ε / 2 := by
        simp only [δ₀, show J + 4 = (J + 3) + 1 by omega, pow_succ]
        field_simp
      have hm := mul_le_mul_of_nonneg_right h16_le (le_of_lt hδ₀_pos)
      linarith only [hm, heq]
    linarith only [hpow1, hpow2, hpow3, hpow4]
  have hadd_dbl : ((B'_star + B'_star).card : ℝ) ≤ M_G ^ (6 * ε) * (B'_star.card : ℝ) := by
    have hruzsa : ((B'_star + B'_star).card : ℝ) * (B'_star.card : ℝ) ≤
        ((B'_star - B'_star).card : ℝ) ^ 2 := by
      have h := Finset.ruzsa_triangle_inequality_add_sub_sub B'_star B'_star B'_star
      rw [← sq] at h; exact_mod_cast h
    have hsq : ((B'_star - B'_star).card : ℝ) ^ 2 ≤
        ((2 : ℝ) ^ 17 * M_G ^ ((11 / 4 : ℝ) * ε) * (B'_star.card : ℝ)) ^ 2 := by
      have hnn : 0 ≤ ((B'_star - B'_star).card : ℝ) := Nat.cast_nonneg _
      gcongr
    have hsq_eq : ((2 : ℝ) ^ 17 * M_G ^ ((11 / 4 : ℝ) * ε) * (B'_star.card : ℝ)) ^ 2 =
        ((2 : ℝ) ^ 34 * M_G ^ ((11 / 2 : ℝ) * ε) * (B'_star.card : ℝ)) * (B'_star.card : ℝ) := by
      have hpow : (M_G ^ ((11 / 4 : ℝ) * ε)) ^ 2 = M_G ^ ((11 / 2 : ℝ) * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]; congr 1; push_cast; ring
      calc ((2 : ℝ) ^ 17 * M_G ^ ((11 / 4 : ℝ) * ε) * (B'_star.card : ℝ)) ^ 2
          = (2 : ℝ) ^ 34 * (M_G ^ ((11 / 4 : ℝ) * ε)) ^ 2 * (B'_star.card : ℝ) ^ 2 := by ring
        _ = (2 : ℝ) ^ 34 * M_G ^ ((11 / 2 : ℝ) * ε) * (B'_star.card : ℝ) ^ 2 := by rw [hpow]
        _ = ((2 : ℝ) ^ 34 * M_G ^ ((11 / 2 : ℝ) * ε) * (B'_star.card : ℝ)) * (B'_star.card : ℝ) := by
            ring
    have h1 : ((B'_star + B'_star).card : ℝ) ≤
        (2 : ℝ) ^ 34 * M_G ^ ((11 / 2 : ℝ) * ε) * (B'_star.card : ℝ) :=
      le_of_mul_le_mul_right (by linarith only [hruzsa, hsq, hsq_eq]) hB'_pos
    have h2 : (2 : ℝ) ^ 34 * M_G ^ ((11 / 2 : ℝ) * ε) ≤ M_G ^ (6 * ε) := by
      calc (2 : ℝ) ^ 34 * M_G ^ ((11 / 2 : ℝ) * ε)
          ≤ M_G ^ (ε / 2) * M_G ^ ((11 / 2 : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right h2_34_le (le_of_lt (Real.rpow_pos_of_pos hM_pos _))
        _ = M_G ^ (6 * ε) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hB'_pos))
  exact ⟨x₀, hx₀, B'_star, hB'_sub, hB'_ne, hB'_sz, hadd_dbl⟩

/-- **DRC + `torsion_PFR` Subgroup Extraction with Explicit `M^2`-Coset Covering of `B'_star - B'_star`**:
Applies `directed_neighborhood_drc_bsg_doubling`, Ruzsa's triangle inequality, and `torsion_PFR`
(`PFR.TorsionEndgame`) to obtain a subgroup `K ≤ G`, a translate set `cfin` with
`|cfin| ≤ M_G^(E_c * ε)` (`E_c = 1536 * p^3 + 7`), a dense slice `B'_star` whose difference set
admits the explicit `M^2`-coset covering `B'_star - B'_star ⊆ (cfin - cfin) + K` with
`|(cfin - cfin)| ≤ |cfin|^2 ≤ M_G^(2 * E_c * ε)`, subgroup additive energy
`E(A, K) ≥ (κ_star^2 / (4 |cfin|^2)) |A| |K|^2`, and coset concentration on `B_star`. -/
theorem pfr_subgroup_from_drc [Fintype G]
    {p : ℕ} (hp : p ≥ 2) (htorsion : ∀ x : G, p • x = 0)
    (A B_star D_star : Finset G) (hBstar_ne : B_star.Nonempty)
    {ε κ_star ρ_star : ℝ} (hε : 0 < ε)
    (hM_base : (8 : ℝ) ≤ (Fintype.card G : ℝ) ^ (ε / (2 : ℝ) ^ (Nat.ceil (2 / ε) + 4)))
    (hpM : (p : ℝ) ≤ (Fintype.card G : ℝ) ^ ε)
    (hκs_ge : (Fintype.card G : ℝ) ^ (-(ε / 16)) ≤ κ_star)
    (hρs_ge : (Fintype.card G : ℝ) ^ (-(ε / 8)) ≤ ρ_star) (hρs_le : ρ_star ≤ 1)
    (hD_sz : (D_star.card : ℝ) ≤ (Fintype.card G : ℝ) ^ (ε / 2) * (B_star.card : ℝ))
    (hD_rep : ∀ d ∈ D_star, (κ_star / 2) * (A.card : ℝ) ≤ (diffRep A d : ℝ))
    (hD_edge : ρ_star * (B_star.card : ℝ) ^ 2 ≤
      (((B_star ×ˢ B_star).filter (fun p => p.1 - p.2 ∈ D_star)).card : ℝ)) :
    let M_G : ℝ := (Fintype.card G : ℝ)
    let E_c : ℝ := 1536 * (p : ℝ) ^ 3 + 7
    ∃ (K : AddSubgroup G) (z_star : G) (cfin B'_star : Finset G),
      let Kfin : Finset G := (K : Set G).toFinset
      0 < (cfin.card : ℝ) ∧
      (cfin.card : ℝ) ≤ M_G ^ (E_c * ε) ∧
      B'_star ⊆ cfin + Kfin ∧
      B'_star - B'_star ⊆ (cfin - cfin) + Kfin ∧
      ((cfin - cfin).card : ℝ) ≤ M_G ^ (2 * E_c * ε) ∧
      (κ_star ^ 2 / (4 * (cfin.card : ℝ) ^ 2)) * (A.card : ℝ) * (Kfin.card : ℝ) ^ 2 ≤
        (additiveEnergy A Kfin : ℝ) ∧
      (ρ_star / (2 * (cfin.card : ℝ))) * (B_star.card : ℝ) ≤
        ((B_star.filter (fun b => b - z_star ∈ K)).card : ℝ) := by
  intro M_G E_c
  let J : ℕ := Nat.ceil (2 / ε)
  let δ₀ : ℝ := ε / (2 : ℝ) ^ (J + 4)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hM_gt_one : (1 : ℝ) < M_G := by
    by_contra hle
    push Not at hle
    have hpow_le : M_G ^ δ₀ ≤ 1 := by
      calc M_G ^ δ₀ ≤ (1 : ℝ) ^ δ₀ := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (le_of_lt hδ₀_pos)
        _ = 1 := Real.one_rpow _
    linarith only [hM_base, hpow_le]
  have hM_pos : (0 : ℝ) < M_G := lt_trans zero_lt_one hM_gt_one
  have hκs_pos : 0 < κ_star := lt_of_lt_of_le (Real.rpow_pos_of_pos hM_pos _) hκs_ge
  obtain ⟨x₀, _hx₀, B'_star, hB'_sub, hB'_ne, hB'_sz, hadd_dbl⟩ :=
    drc_to_add_doubling B_star D_star hBstar_ne hε hM_base hρs_ge hρs_le hD_sz hD_edge
  have hPFR_hyp : (Nat.card ((B'_star : Set G) + (B'_star : Set G)) : ℝ) ≤
      M_G ^ (6 * ε) * ((B'_star : Set G).ncard : ℝ) := by
    rw [← Finset.coe_add, Nat.card_coe_set_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hadd_dbl
  obtain ⟨K, c, _hcfin, _hKfin, hc_card, hK_le_B', hB'_cov⟩ :=
    torsion_PFR hp htorsion B'_star.finite_toSet (Finset.coe_nonempty.mpr hB'_ne) hPFR_hyp
  let Kfin : Finset G := (K : Set G).toFinset
  let cfin : Finset G := c.toFinset
  have hcfin_eq : (cfin.card : ℝ) = (Nat.card c : ℝ) := by
    have : cfin.card = Nat.card c := by rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    exact_mod_cast this
  have hKfin_le : (Kfin.card : ℝ) ≤ (B'_star.card : ℝ) := by
    have h1 : Kfin.card = (K : Set G).ncard := (Set.ncard_eq_toFinset_card' (K : Set G)).symm
    have h2 : (B'_star : Set G).ncard = B'_star.card := Set.ncard_coe_finset B'_star
    rw [h2, ← h1] at hK_le_B'; exact_mod_cast hK_le_B'
  have hcfin_ub : (cfin.card : ℝ) ≤ M_G ^ (E_c * ε) := by
    rw [hcfin_eq]
    have hpow : (M_G ^ (6 * ε)) ^ (256 * p ^ 3 + 1) =
        M_G ^ ((1536 * (p : ℝ) ^ 3 + 6) * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]; congr 1; push_cast; ring
    have h1 : (Nat.card c : ℝ) ≤ (p : ℝ) * M_G ^ ((1536 * (p : ℝ) ^ 3 + 6) * ε) := by
      rw [← hpow]; exact le_of_lt hc_card
    have h2 := mul_le_mul_of_nonneg_right hpM
      (le_of_lt (Real.rpow_pos_of_pos hM_pos ((1536 * (p : ℝ) ^ 3 + 6) * ε)))
    have h3 : M_G ^ ε * M_G ^ ((1536 * (p : ℝ) ^ 3 + 6) * ε) = M_G ^ (E_c * ε) := by
      rw [← Real.rpow_add hM_pos]; congr 1; simp only [E_c]; ring
    linarith only [h1, h2, h3]
  have hB'_cov_fin : B'_star ⊆ cfin + Kfin := by
    intro y hy
    rcases Set.mem_add.mp (hB'_cov (Finset.mem_coe.mpr hy)) with ⟨z, hz, k, hk, hzk⟩
    exact hzk ▸ Finset.add_mem_add (Set.mem_toFinset.mpr hz) (Set.mem_toFinset.mpr hk)
  obtain ⟨hdiff_cov, hcc_sq⟩ := diffset_coset_covering_sq B'_star cfin K hB'_cov_fin
  have hcc_ub : ((cfin - cfin).card : ℝ) ≤ M_G ^ (2 * E_c * ε) := by
    have h1 : (cfin.card : ℝ) ^ 2 ≤ (M_G ^ (E_c * ε)) ^ 2 := by
      have : 0 ≤ (cfin.card : ℝ) := Nat.cast_nonneg _
      gcongr
    have h2 : (M_G ^ (E_c * ε)) ^ 2 = M_G ^ (2 * E_c * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]; congr 1; push_cast; ring
    linarith only [hcc_sq, h1, h2]
  have hcfin_ne : cfin.Nonempty := by
    obtain ⟨b, hb⟩ := hB'_ne
    rcases Set.mem_add.mp (hB'_cov (Finset.mem_coe.mpr hb)) with ⟨z, hz, _k, _hk, _⟩
    exact ⟨z, Set.mem_toFinset.mpr hz⟩
  have hcfin_pos : (0 : ℝ) < (cfin.card : ℝ) := Nat.cast_pos.mpr hcfin_ne.card_pos
  have hcov_sum : (B'_star.card : ℝ) ≤
      ∑ z ∈ cfin, ((B'_star.filter (fun y => y - z ∈ K)).card : ℝ) := by
    have hsub : B'_star ⊆ cfin.biUnion (fun z => B'_star.filter (fun y => y - z ∈ K)) := by
      intro y hy
      rcases Set.mem_add.mp (hB'_cov (Finset.mem_coe.mpr hy)) with ⟨z, hz, k, hk, hzk⟩
      refine Finset.mem_biUnion.mpr ⟨z, Set.mem_toFinset.mpr hz, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
      rw [sub_eq_of_eq_add' hzk.symm]; exact hk
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have havg_c : (cfin.card : ℝ) * ((B'_star.card : ℝ) / (cfin.card : ℝ)) ≤
      ∑ z ∈ cfin, ((B'_star.filter (fun y => y - z ∈ K)).card : ℝ) := by
    have : (cfin.card : ℝ) * ((B'_star.card : ℝ) / (cfin.card : ℝ)) = (B'_star.card : ℝ) := by
      field_simp
    linarith only [hcov_sum, this]
  obtain ⟨z_star, _hz_star, hB''_sz⟩ := exists_ge_of_card_mul_le_sum cfin hcfin_ne
    (fun z => ((B'_star.filter (fun y => y - z ∈ K)).card : ℝ)) havg_c
  let B'' : Finset G := B'_star.filter (fun y => y - z_star ∈ K)
  have hE_B'' := x0_diff_cauchy_schwarz_energy A B_star D_star B'' x₀ (le_of_lt hκs_pos)
    ((Finset.filter_subset _ _).trans hB'_sub) hD_rep
  have hE_Kfin : (κ_star ^ 2 / (4 * (cfin.card : ℝ) ^ 2)) * (A.card : ℝ) * (Kfin.card : ℝ) ^ 2 ≤
      (additiveEnergy A Kfin : ℝ) := by
    have hsub_K : B''.image (fun y => y - z_star) ⊆ Kfin := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact Set.mem_toFinset.mpr (Finset.mem_filter.mp hy).2
    have hE_le : (additiveEnergy A B'' : ℝ) ≤ (additiveEnergy A Kfin : ℝ) := by
      exact_mod_cast (by
        rw [← additiveEnergy_image_sub_right A B'' z_star]
        exact additiveEnergy_mono_right A hsub_K)
    have hK_div_le : (Kfin.card : ℝ) / (cfin.card : ℝ) ≤ (B''.card : ℝ) :=
      le_trans (div_le_div_of_nonneg_right hKfin_le (le_of_lt hcfin_pos)) hB''_sz
    have hsq : ((Kfin.card : ℝ) / (cfin.card : ℝ)) ^ 2 ≤ (B''.card : ℝ) ^ 2 := by
      have hnn : 0 ≤ (Kfin.card : ℝ) / (cfin.card : ℝ) := by positivity
      gcongr
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (κ_star ^ 2 / 4) * (A.card : ℝ))
    have hrw : (κ_star ^ 2 / 4) * (A.card : ℝ) * ((Kfin.card : ℝ) / (cfin.card : ℝ)) ^ 2 =
        (κ_star ^ 2 / (4 * (cfin.card : ℝ) ^ 2)) * (A.card : ℝ) * (Kfin.card : ℝ) ^ 2 := by
      field_simp
    linarith only [hE_B'', hE_le, hmul, hrw]
  have hcoset_star : (ρ_star / (2 * (cfin.card : ℝ))) * (B_star.card : ℝ) ≤
      ((B_star.filter (fun b => b - z_star ∈ K)).card : ℝ) := by
    have hsub_B : B'' ⊆ B_star.filter (fun b => b - z_star ∈ K) := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hB'_sub hy'.1)).1, hy'.2⟩
    have hcard_le : (B''.card : ℝ) ≤ ((B_star.filter (fun b => b - z_star ∈ K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_B
    have h1 : (ρ_star / (2 * (cfin.card : ℝ))) * (B_star.card : ℝ) ≤
        (B'_star.card : ℝ) / (cfin.card : ℝ) := by
      have hm := div_le_div_of_nonneg_right hB'_sz (le_of_lt hcfin_pos)
      have hrw : (ρ_star / 2) * (B_star.card : ℝ) / (cfin.card : ℝ) =
          (ρ_star / (2 * (cfin.card : ℝ))) * (B_star.card : ℝ) := by ring
      linarith only [hm, hrw]
    exact le_trans h1 (le_trans hB''_sz hcard_le)
  exact ⟨K, z_star, cfin, B'_star, hcfin_pos, hcfin_ub, hB'_cov_fin, hdiff_cov, hcc_ub,
    hE_Kfin, hcoset_star⟩

/-- **Complete Link 1 Step 2 Theorem (Section 3, Lemma `lem:asymmetric-bsg-pfr`)**:
In any finite `p`-torsion abelian group `G` (`p ≥ 2`) of size `M_G = Fintype.card G`,
under the explicit base hypothesis `hM_base : 8 ≤ M_G ^ δ₀` (absorbing all `4^{-(2^j-1)}` factors),
`hM_log : 2 (⌊log₂ M_G⌋ + 1) ≤ M_G ^ δ₀`, and `hpM : p ≤ M_G ^ ε`, large additive energy
`E(A, B) ≥ M_G^(-δ₀) |A| |B|^2` produces (via dyadic popular-difference iteration, directed DRC,
explicit `M^2`-coset covering via `PFR.TorsionEndgame`, and exact `θ`-cancelling coset pullback)
a subgroup `K ≤ G`, a dense `K`-structured subset `A' ⊆ A`, and a dense `K`-coset slice `B' ⊆ B`
with explicit polynomial exponent `C_link_torsion p = 3072 * p^3 + 15`. -/
theorem asymmetric_bsg_pfr_torsion [Fintype G]
    {p : ℕ} (hp : p ≥ 2) (htorsion : ∀ x : G, p • x = 0)
    (A B : Finset G) (hAne : A.Nonempty) (hBne : B.Nonempty)
    {ε : ℝ} (hε : 0 < ε)
    (hM_base : (8 : ℝ) ≤ (Fintype.card G : ℝ) ^ (ε / (2 : ℝ) ^ (Nat.ceil (2 / ε) + 4)))
    (hM_log : (2 * ((Nat.log 2 (Fintype.card G) + 1) : ℝ)) ≤
      (Fintype.card G : ℝ) ^ (ε / (2 : ℝ) ^ (Nat.ceil (2 / ε) + 4)))
    (hpM : (p : ℝ) ≤ (Fintype.card G : ℝ) ^ ε)
    (henergy : (Fintype.card G : ℝ) ^ (-(ε / (2 : ℝ) ^ (Nat.ceil (2 / ε) + 4))) *
      (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤ (additiveEnergy A B : ℝ)) :
    let M_G : ℝ := (Fintype.card G : ℝ)
    let C_link : ℝ := C_link_torsion p
    ∃ (K : AddSubgroup G) (A' : Finset G) (z : G),
      let Kfin : Finset G := (K : Set G).toFinset
      let B' : Finset G := B.filter (fun b => b - z ∈ K)
      A' ⊆ A ∧ A'.Nonempty ∧
      M_G ^ (-(C_link * ε)) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' + Kfin).card : ℝ) ≤ M_G ^ (C_link * ε) * (A'.card : ℝ) ∧
      (Fintype.card K : ℝ) ≤ M_G ^ (C_link * ε) * (A.card : ℝ) ∧
      B'.Nonempty ∧
      M_G ^ (-(C_link * ε)) * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
      (∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁ - b₂ ∈ K) := by
  intro M_G C_link
  let J : ℕ := Nat.ceil (2 / ε)
  let δ₀ : ℝ := ε / (2 : ℝ) ^ (J + 4)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hJ_pos : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : (2 / ε : ℝ) ≤ (J : ℝ) := Nat.le_ceil (2 / ε)
    rw [h0] at hle
    have hpos : (0 : ℝ) < 2 / ε := by positivity
    linarith only [hle, hpos])
  have hM_gt_one : (1 : ℝ) < M_G := by
    by_contra hle
    push Not at hle
    have hpow_le : M_G ^ δ₀ ≤ 1 := by
      calc M_G ^ δ₀ ≤ (1 : ℝ) ^ δ₀ := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (le_of_lt hδ₀_pos)
        _ = 1 := Real.one_rpow _
    linarith only [hM_base, hpow_le]
  have hM_pos : (0 : ℝ) < M_G := lt_trans zero_lt_one hM_gt_one
  have hM_ge_one : (1 : ℝ) ≤ M_G := le_of_lt hM_gt_one
  have hB0_sz : M_G ^ (((0 : ℕ) : ℝ) * (ε / 2)) ≤ (B.card : ℝ) := by
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero]; exact_mod_cast hBne.card_pos
  have hE0 : M_G ^ (-(((2 : ℝ) ^ (0 + 1) - 1) * δ₀)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤
      (additiveEnergy A B : ℝ) := by
    have : -(((2 : ℝ) ^ (0 + 1) - 1) * δ₀) = -δ₀ := by norm_num
    rw [this]; exact henergy
  obtain ⟨B_star, D_star, κ_star, ρ_star, hBstar_ne, hκs_ge, _hκs_le, hρs_ge, hρs_le,
      hD_sz, hD_rep, hD_edge, hback⟩ :=
    popular_iteration_induct A hAne hε hM_base hM_log (J - 1) 0 (by omega) B hBne hB0_sz hE0
  obtain ⟨K, z_star, cfin, _B'_star, hc_pos, hc_ub, _hB'_cov, _hdiff_cov, _hcc_ub,
      hE_Kfin, hcoset_star⟩ :=
    pfr_subgroup_from_drc hp htorsion A B_star D_star hBstar_ne hε hM_base hpM
      hκs_ge hρs_ge hρs_le hD_sz hD_rep hD_edge
  let Kfin : Finset G := (K : Set G).toFinset
  let c_card : ℝ := (cfin.card : ℝ)
  let E_c : ℝ := 1536 * (p : ℝ) ^ 3 + 7
  have hκs_pos : 0 < κ_star := lt_of_lt_of_le (Real.rpow_pos_of_pos hM_pos _) hκs_ge
  have hρs_pos : 0 < ρ_star := lt_of_lt_of_le (Real.rpow_pos_of_pos hM_pos _) hρs_ge
  let η_K : ℝ := κ_star ^ 2 / (4 * c_card ^ 2)
  have hη_K_pos : 0 < η_K := by positivity
  obtain ⟨A', hA'_sub, hA'_ne, hA'_sz, hA'_K⟩ :=
    coset_markov_of_subgroup_energy A K hAne hη_K_pos hE_Kfin
  have h8_le_eps16 : (8 : ℝ) ≤ M_G ^ (ε / 16) := by
    have hδ_le : δ₀ ≤ ε / 16 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have heq : (2 : ℝ) ^ (J + 4) = (2 : ℝ) ^ J * 16 := by rw [pow_add]; norm_num
      simp only [δ₀, heq]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [h1, hε]
    exact le_trans hM_base (Real.rpow_le_rpow_of_exponent_le hM_ge_one hδ_le)
  have hη_half_ge : M_G ^ (-(C_link * ε)) ≤ η_K / 2 := by
    have hκ2 : M_G ^ (-(ε / 8)) ≤ κ_star ^ 2 := by
      have h1 : (M_G ^ (-(ε / 16))) ^ 2 ≤ κ_star ^ 2 := by
        have : 0 ≤ M_G ^ (-(ε / 16)) := le_of_lt (Real.rpow_pos_of_pos hM_pos _)
        gcongr
      have h2 : (M_G ^ (-(ε / 16))) ^ 2 = M_G ^ (-(ε / 8)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]; congr 1; push_cast; ring
      linarith only [h1, h2]
    have hc2 : (8 : ℝ) * c_card ^ 2 ≤ M_G ^ ((2 * E_c + 1 / 16 : ℝ) * ε) := by
      have h1 : c_card ^ 2 ≤ M_G ^ ((2 * E_c) * ε) := by
        have hsq : c_card ^ 2 ≤ (M_G ^ (E_c * ε)) ^ 2 := by
          have : 0 ≤ c_card := le_of_lt hc_pos; gcongr
        have hrw : (M_G ^ (E_c * ε)) ^ 2 = M_G ^ ((2 * E_c) * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]; congr 1; push_cast; ring
        linarith only [hsq, hrw]
      calc (8 : ℝ) * c_card ^ 2
          ≤ M_G ^ (ε / 16) * M_G ^ ((2 * E_c) * ε) :=
            mul_le_mul h8_le_eps16 h1 (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hM_pos _))
        _ = M_G ^ ((2 * E_c + 1 / 16 : ℝ) * ε) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
    have hdiv : M_G ^ (-(ε / 8)) / M_G ^ ((2 * E_c + 1 / 16 : ℝ) * ε) ≤
        κ_star ^ 2 / (8 * c_card ^ 2) :=
      div_le_div₀ (sq_nonneg κ_star) hκ2 (by positivity) hc2
    have hη_eq : η_K / 2 = κ_star ^ 2 / (8 * c_card ^ 2) := by simp only [η_K]; ring
    have hsub_eq : M_G ^ (-(ε / 8)) / M_G ^ ((2 * E_c + 1 / 16 : ℝ) * ε) =
        M_G ^ (-((2 * E_c + 3 / 16 : ℝ) * ε)) := by rw [← Real.rpow_sub hM_pos]; congr 1; ring
    have hexp_le : -(C_link * ε) ≤ -((2 * E_c + 3 / 16 : ℝ) * ε) := by
      have hp3 : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
      have hC : 2 * E_c + 3 / 16 ≤ C_link := by
        simp only [C_link, C_link_torsion, E_c]; linarith only [hp3]
      nlinarith only [hC, hε]
    have hmono := Real.rpow_le_rpow_of_exponent_le hM_ge_one hexp_le
    linarith only [hdiv, hη_eq, hsub_eq, hmono]
  have hA'_sz_final : M_G ^ (-(C_link * ε)) * (A.card : ℝ) ≤ (A'.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hη_half_ge (Nat.cast_nonneg _)) hA'_sz
  have hA'_K_final : ((A' + Kfin).card : ℝ) ≤ M_G ^ (C_link * ε) * (A'.card : ℝ) := by
    have hinv : 2 / η_K ≤ M_G ^ (C_link * ε) := by
      have h1 : (η_K / 2)⁻¹ ≤ (M_G ^ (-(C_link * ε)))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hM_pos (-(C_link * ε))) hη_half_ge
      have h2 : (η_K / 2)⁻¹ = 2 / η_K := by field_simp
      have h3 : (M_G ^ (-(C_link * ε)))⁻¹ = M_G ^ (C_link * ε) := by
        rw [Real.rpow_neg (le_of_lt hM_pos), inv_inv]
      linarith only [h1, h2, h3]
    exact le_trans hA'_K (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _))
  let γ_star : ℝ := ρ_star / (2 * c_card)
  have hγ_star_nn : 0 ≤ γ_star := by positivity
  obtain ⟨z, hz_back⟩ := hback K z_star γ_star hγ_star_nn hcoset_star
  let B' : Finset G := B.filter (fun b => b - z ∈ K)
  have hB'_sz_final : M_G ^ (-(C_link * ε)) * (B.card : ℝ) ≤ (B'.card : ℝ) := by
    have hγ_ge : M_G ^ (-((E_c + 3 / 16 : ℝ) * ε)) ≤ γ_star := by
      have h2c : 2 * c_card ≤ M_G ^ ((E_c + 1 / 16 : ℝ) * ε) := by
        have h2_le : (2 : ℝ) ≤ M_G ^ (ε / 16) := by linarith only [h8_le_eps16]
        calc 2 * c_card
            ≤ M_G ^ (ε / 16) * M_G ^ (E_c * ε) :=
              mul_le_mul h2_le hc_ub (le_of_lt hc_pos) (le_of_lt (Real.rpow_pos_of_pos hM_pos _))
          _ = M_G ^ ((E_c + 1 / 16 : ℝ) * ε) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
      have hdiv : M_G ^ (-(ε / 8)) / M_G ^ ((E_c + 1 / 16 : ℝ) * ε) ≤ ρ_star / (2 * c_card) :=
        div_le_div₀ (le_of_lt hρs_pos) hρs_ge (by positivity) h2c
      have hrw : M_G ^ (-(ε / 8)) / M_G ^ ((E_c + 1 / 16 : ℝ) * ε) =
          M_G ^ (-((E_c + 3 / 16 : ℝ) * ε)) := by rw [← Real.rpow_sub hM_pos]; congr 1; ring
      simpa only [γ_star, hrw] using hdiv
    have hrem_le : remExp 0 (J - 1) * δ₀ ≤ ε / 4 := by
      have hJ_lt : (J : ℝ) ≤ (2 : ℝ) ^ J := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := J))
      have hrem_ub : remExp 0 (J - 1) ≤ (2 : ℝ) ^ (J + 2) := by
        simp only [remExp]
        have h1 : 0 + (J - 1) + 1 = J := by omega
        rw [h1]
        have h01 : (2 : ℝ) ^ (0 + 1) = 2 := by norm_num
        have h2 : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J 1
        have h3 : (2 : ℝ) ^ (J + 2) = 4 * (2 : ℝ) ^ J := by rw [pow_add]; ring
        have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ J := by positivity
        linarith only [hJ_lt, h01, h2, h3, h4]
      have hmul := mul_le_mul_of_nonneg_right hrem_ub (le_of_lt hδ₀_pos)
      have heq : (2 : ℝ) ^ (J + 2) * δ₀ = ε / 4 := by
        have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
        simp only [δ₀, show J + 4 = (J + 2) + 2 by omega, pow_add, h22]
        field_simp
      linarith only [hmul, heq]
    have hrem_pow : M_G ^ (-(ε / 4)) ≤ M_G ^ (-(remExp 0 (J - 1) * δ₀)) :=
      Real.rpow_le_rpow_of_exponent_le hM_ge_one (by linarith only [hrem_le])
    have hprod_ge : M_G ^ (-(C_link * ε)) ≤ γ_star * M_G ^ (-(remExp 0 (J - 1) * δ₀)) := by
      have h1 : M_G ^ (-((E_c + 3 / 16 : ℝ) * ε)) * M_G ^ (-(ε / 4)) ≤
          γ_star * M_G ^ (-(remExp 0 (J - 1) * δ₀)) :=
        mul_le_mul hγ_ge hrem_pow (le_of_lt (Real.rpow_pos_of_pos hM_pos (-(ε / 4)))) hγ_star_nn
      have h2 : M_G ^ (-((E_c + 3 / 16 : ℝ) * ε)) * M_G ^ (-(ε / 4)) =
          M_G ^ (-((E_c + 7 / 16 : ℝ) * ε)) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
      have hp3 : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
      have hC : E_c + 7 / 16 ≤ C_link := by
        simp only [C_link, C_link_torsion, E_c]; linarith only [hp3]
      have h3 : M_G ^ (-(C_link * ε)) ≤ M_G ^ (-((E_c + 7 / 16 : ℝ) * ε)) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge_one (by nlinarith only [hC, hε])
      linarith only [h1, h2, h3]
    exact le_trans (mul_le_mul_of_nonneg_right hprod_ge (Nat.cast_nonneg _)) hz_back
  have hB'_ne_final : B'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (B'.card : ℝ) = 0 := by simp [hemp]
    have hpos : (0 : ℝ) < M_G ^ (-(C_link * ε)) * (B.card : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hM_pos _) (Nat.cast_pos.mpr hBne.card_pos)
    linarith only [hB'_sz_final, h0, hpos]
  have hB'_diff_K : ∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁ - b₂ ∈ K := by
    intro b₁ hb₁ b₂ hb₂
    have heq : b₁ - b₂ = (b₁ - z) - (b₂ - z) := by abel
    rw [heq]
    exact K.sub_mem (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2
  have hK_card_final : (Fintype.card K : ℝ) ≤ M_G ^ (C_link * ε) * (A.card : ℝ) := by
    obtain ⟨a₀, ha₀⟩ := hA'_ne
    have hK_le_sum : Kfin.card ≤ (A' + Kfin).card := by
      have himg : Kfin.image (fun k => a₀ + k) ⊆ A' + Kfin := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        exact Finset.add_mem_add ha₀ hk
      have hcard_img : (Kfin.image (fun k => a₀ + k)).card = Kfin.card :=
        Finset.card_image_of_injective Kfin (fun _ _ h => add_left_cancel h)
      exact hcard_img ▸ Finset.card_le_card himg
    have hK_eq : Fintype.card K = Kfin.card := by
      simp only [Kfin, Set.toFinset_card]; rfl
    have h1 : (Fintype.card K : ℝ) ≤ ((A' + Kfin).card : ℝ) := by
      rw [hK_eq]; exact_mod_cast hK_le_sum
    have h2 : (A'.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA'_sub)
    have h3 : M_G ^ (C_link * ε) * (A'.card : ℝ) ≤ M_G ^ (C_link * ε) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.rpow_pos_of_pos hM_pos _))
    linarith only [h1, hA'_K_final, h3]
  exact ⟨K, A', z, hA'_sub, hA'_ne, hA'_sz_final, hA'_K_final, hK_card_final, hB'_ne_final,
    hB'_sz_final, hB'_diff_K⟩

end AsymmetricBSGPFRTorsion

end CharpKneserGMT.AsymmetricBSGPFR
