import CharpKneserGMT.KneserThomaeThresholds
import CharpKneserGMT.FiniteDysonMannBohr
import CharpKneserGMT.AsymmetricBSGPFR
import CharpKneserGMT.GreedyAndValuationEchelon
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Pointwise Classical

namespace CharpKneserGMT.UnconditionalL2AndBridges

open CharpKneserGMT.KneserThomaeThresholds
open CharpKneserGMT.FiniteDysonMannBohr
open CharpKneserGMT.AsymmetricBSGPFR
open CharpKneserGMT.GreedyAndValuationEchelon

/-!
# Part 1: One-Line Subgroup Homomorphism Collapse (Lemma 4.2)
-/

section SubgroupCollapse

/-- **Lemma 4.2 (Subgroup Homomorphism Collapse)**:
If `G' ⊆ H × H` has density at least `K⁻¹` and its image under `(a, b) ↦ a + ψ b` has size
at most `M |H|`, then `|H ⊔ ψ(H)| ≤ K M |H|`. -/
theorem subgroup_hom_sumset_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) (ψ : G →+ G) (G' : Finset (G × G))
    (hG'_sub : ∀ p ∈ G', p.1 ∈ H ∧ p.2 ∈ H)
    {K M : ℝ} (hK : 0 < K) (_hM : 0 ≤ M)
    (hG'_card : K⁻¹ * (Fintype.card H : ℝ) ^ 2 ≤ (G'.card : ℝ))
    (himg : ((G'.image (fun p => p.1 + ψ p.2)).card : ℝ) ≤ M * (Fintype.card H : ℝ)) :
    (Fintype.card ↥(H ⊔ H.map ψ) : ℝ) ≤ K * M * (Fintype.card H : ℝ) := by
  let W : AddSubgroup G := H ⊔ H.map ψ
  let φ : H × H →+ W :=
    { toFun := fun p => ⟨p.1.1 + ψ p.2.1,
        W.add_mem (le_sup_left (a := H) (b := H.map ψ) p.1.2)
          (le_sup_right (a := H) (b := H.map ψ) ⟨p.2.1, p.2.2, rfl⟩)⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun p q => Subtype.ext (by
        change (p.1.1 + q.1.1) + ψ (p.2.1 + q.2.1) = (p.1.1 + ψ p.2.1) + (q.1.1 + ψ q.2.1)
        rw [map_add]; abel) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    rcases AddSubgroup.mem_sup.mp hz with ⟨a, ha, x, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext rfl⟩
  have hfib : ∀ w : W, (Finset.univ.filter (fun p : H × H => φ p = w)).card =
      Fintype.card φ.ker := by
    intro w
    obtain ⟨p₀, rfl⟩ := hsurj w
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun p => ⟨p.1 - p₀, by
          rw [AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp p.2).2, sub_self]⟩
        invFun := fun k => ⟨p₀ + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, AddMonoidHom.mem_ker.mp k.2, add_zero]⟩⟩
        left_inv := fun p => Subtype.ext (add_sub_cancel p₀ p.1)
        right_inv := fun k => Subtype.ext (add_sub_cancel_left p₀ k.1) }
  have hcard_mul : (Fintype.card H) ^ 2 = Fintype.card W * Fintype.card φ.ker := by
    have hsum : Fintype.card (H × H) =
        ∑ w : W, (Finset.univ.filter (fun p : H × H => φ p = w)).card := by
      rw [← Finset.card_univ]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      have h1 : ∀ p : H × H, (∑ w : W, if φ p = w then 1 else 0) = 1 := fun p => by
        rw [Finset.sum_ite_eq]; simp
      simp [h1]
    rw [Fintype.card_prod, ← sq] at hsum
    rw [hsum]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let imgG' : Finset G := G'.image (fun p => p.1 + ψ p.2)
  have hG'_le : G'.card ≤ imgG'.card * Fintype.card φ.ker := by
    have hpart : G'.card = ∑ y ∈ imgG', (G'.filter (fun p => p.1 + ψ p.2 = y)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (t := imgG') (f := fun p => p.1 + ψ p.2)]
      intro p hp
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rw [hpart]
    calc ∑ y ∈ imgG', (G'.filter (fun p => p.1 + ψ p.2 = y)).card
        ≤ ∑ _y ∈ imgG', Fintype.card φ.ker := by
          apply Finset.sum_le_sum
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨p₀, hp₀, rfl⟩
          have hyW : p₀.1 + ψ p₀.2 ∈ W :=
            W.add_mem (le_sup_left (a := H) (b := H.map ψ) (hG'_sub p₀ hp₀).1)
              (le_sup_right (a := H) (b := H.map ψ) ⟨p₀.2, (hG'_sub p₀ hp₀).2, rfl⟩)
          rw [← hfib ⟨p₀.1 + ψ p₀.2, hyW⟩]
          refine Finset.card_le_card_of_injOn
            (fun p : G × G =>
              if h : p.1 ∈ H ∧ p.2 ∈ H then (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
              else (⟨0, H.zero_mem⟩, ⟨0, H.zero_mem⟩)) ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpG', hpeq⟩
            have hpH := hG'_sub p hpG'
            simp only [hpH, and_self, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Subtype.ext hpeq
          · intro p₁ hp₁ p₂ hp₂ hEq
            have hp₁H := hG'_sub p₁ (Finset.mem_filter.mp hp₁).1
            have hp₂H := hG'_sub p₂ (Finset.mem_filter.mp hp₂).1
            simp only [hp₁H, hp₂H, and_self, ↓reduceDIte, Prod.mk.injEq, Subtype.mk.injEq] at hEq
            exact Prod.ext hEq.1 hEq.2
      _ = imgG'.card * Fintype.card φ.ker := by rw [Finset.sum_const, smul_eq_mul]
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by
    have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hprod_nat : G'.card * Fintype.card W ≤ imgG'.card * (Fintype.card H) ^ 2 := by
    calc G'.card * Fintype.card W
        ≤ (imgG'.card * Fintype.card φ.ker) * Fintype.card W :=
          Nat.mul_le_mul_right (Fintype.card W) hG'_le
      _ = imgG'.card * (Fintype.card W * Fintype.card φ.ker) := by ring
      _ = imgG'.card * (Fintype.card H) ^ 2 := by rw [hcard_mul]
  have hprod_r : (G'.card : ℝ) * (Fintype.card W : ℝ) ≤
      (imgG'.card : ℝ) * (Fintype.card H : ℝ) ^ 2 := by exact_mod_cast hprod_nat
  have hstep1 : K⁻¹ * (Fintype.card H : ℝ) ^ 2 * (Fintype.card W : ℝ) ≤
      M * (Fintype.card H : ℝ) * (Fintype.card H : ℝ) ^ 2 := by
    calc K⁻¹ * (Fintype.card H : ℝ) ^ 2 * (Fintype.card W : ℝ)
        ≤ (G'.card : ℝ) * (Fintype.card W : ℝ) :=
          mul_le_mul_of_nonneg_right hG'_card (Nat.cast_nonneg _)
      _ ≤ (imgG'.card : ℝ) * (Fintype.card H : ℝ) ^ 2 := hprod_r
      _ ≤ (M * (Fintype.card H : ℝ)) * (Fintype.card H : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right himg (sq_nonneg _)
  have hstep2 : (K⁻¹ * (Fintype.card W : ℝ)) * (Fintype.card H : ℝ) ^ 2 ≤
      (M * (Fintype.card H : ℝ)) * (Fintype.card H : ℝ) ^ 2 := by
    linarith only [hstep1]
  have hstep3 : K⁻¹ * (Fintype.card W : ℝ) ≤ M * (Fintype.card H : ℝ) :=
    le_of_mul_le_mul_right hstep2 (by positivity)
  have hmulK := mul_le_mul_of_nonneg_left hstep3 (le_of_lt hK)
  have hKcancel : K * (K⁻¹ * (Fintype.card W : ℝ)) = (Fintype.card W : ℝ) := by
    field_simp [ne_of_gt hK]
  have hR : K * (M * (Fintype.card H : ℝ)) = K * M * (Fintype.card H : ℝ) := by ring
  linarith only [hmulK, hKcancel, hR]

/-- Specialization of `subgroup_hom_sumset_bound` to `TruncRing (ZMod p) m` and left
multiplication `ψ = AddMonoidHom.mulLeft c`. -/
theorem subgroup_mul_sumset_bound
    {p m : ℕ} [NeZero p] (H : AddSubgroup (TruncRing (ZMod p) m))
    (c : TruncRing (ZMod p) m) (G' : Finset (TruncRing (ZMod p) m × TruncRing (ZMod p) m))
    (hG'_sub : ∀ q ∈ G', q.1 ∈ H ∧ q.2 ∈ H)
    {K M : ℝ} (hK : 0 < K) (hM : 0 ≤ M)
    (hG'_card : K⁻¹ * (Fintype.card H : ℝ) ^ 2 ≤ (G'.card : ℝ))
    (himg : ((G'.image (fun q => q.1 + c * q.2)).card : ℝ) ≤ M * (Fintype.card H : ℝ)) :
    (Fintype.card ↥(H ⊔ H.map (AddMonoidHom.mulLeft c)) : ℝ) ≤
      K * M * (Fintype.card H : ℝ) :=
  subgroup_hom_sumset_bound H (AddMonoidHom.mulLeft c) G' hG'_sub hK hM hG'_card himg

end SubgroupCollapse

/-!
# Part 2: End-to-End Unconditional Single-Scale Energy Bound for Sets
-/

section UnconditionalEnergySets

private lemma pow_div_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    (x / (k : ℝ)) ^ k ≤ Real.exp x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : x / (k : ℝ) ≤ Real.exp (x / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (k : ℝ))]
  calc (x / (k : ℝ)) ^ k
      ≤ (Real.exp (x / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp ((k : ℝ) * (x / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp x := by congr 1; field_simp [ne_of_gt hk_pos]

private lemma exists_m0_poly_le_rpow {p : ℕ} [Fact p.Prime] (k : ℕ)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      A * ((m : ℝ) + 1) ^ k ≤ (p : ℝ) ^ (c * (m : ℝ)) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  set t : ℝ := c * Real.log (p : ℝ)
  have ht_pos : 0 < t := mul_pos hc hlog_pos
  set d : ℕ := k + 1
  have hd_pos : 1 ≤ d := by omega
  set B : ℝ := (2 : ℝ) ^ k * A * ((d : ℝ) / t) ^ d
  refine ⟨max 1 (Nat.ceil B + 1), le_max_left _ _, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_ge_B : B ≤ (m : ℝ) := by
    have h1 : Nat.ceil B + 1 ≤ m := le_trans (le_max_right _ _) hm
    have h2 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h3 : (Nat.ceil B : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Nat.ceil B ≤ m)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hpow_le : ((m : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (m : ℝ) ^ k := by
    calc ((m : ℝ) + 1) ^ k
        ≤ (2 * (m : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hm1_le k
      _ = (2 : ℝ) ^ k * (m : ℝ) ^ k := mul_pow 2 (m : ℝ) k
  have hterm : A * ((m : ℝ) + 1) ^ k ≤ (t * (m : ℝ) / (d : ℝ)) ^ d := by
    have hdt_pos : 0 < (t / (d : ℝ)) ^ d := by positivity
    have h1 : (2 : ℝ) ^ k * A ≤ (t / (d : ℝ)) ^ d * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hm_ge_B (le_of_lt hdt_pos)
      have heq : (t / (d : ℝ)) ^ d * B = (2 : ℝ) ^ k * A := by
        dsimp only [B]
        have htd : (t / (d : ℝ)) ^ d * ((d : ℝ) / t) ^ d = 1 := by
          rw [← mul_pow]; field_simp [ne_of_gt ht_pos]; ring
        calc (t / (d : ℝ)) ^ d * ((2 : ℝ) ^ k * A * ((d : ℝ) / t) ^ d)
            = (2 : ℝ) ^ k * A * ((t / (d : ℝ)) ^ d * ((d : ℝ) / t) ^ d) := by ring
          _ = (2 : ℝ) ^ k * A := by rw [htd, mul_one]
      linarith
    calc A * ((m : ℝ) + 1) ^ k
        ≤ A * ((2 : ℝ) ^ k * (m : ℝ) ^ k) := mul_le_mul_of_nonneg_left hpow_le hA
      _ = ((2 : ℝ) ^ k * A) * (m : ℝ) ^ k := by ring
      _ ≤ ((t / (d : ℝ)) ^ d * (m : ℝ)) * (m : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (t / (d : ℝ)) ^ d * (m : ℝ) ^ d := by
          dsimp only [d]; rw [pow_succ]; ring
      _ = (t * (m : ℝ) / (d : ℝ)) ^ d := by
          rw [← mul_pow]; congr 1; ring
  have hexp : (t * (m : ℝ) / (d : ℝ)) ^ d ≤ (p : ℝ) ^ (c * (m : ℝ)) := by
    have hrpow : (p : ℝ) ^ (c * (m : ℝ)) = Real.exp (t * (m : ℝ)) := by
      rw [Real.rpow_def_of_pos hp_pos]
      congr 1; dsimp only [t]; ring
    rw [hrpow]
    exact pow_div_le_exp (by positivity) d hd_pos
  exact le_trans hterm hexp

private lemma truncRing_torsion {p m : ℕ} [Fact p.Prime] (x : TruncRing (ZMod p) m) :
    p • x = 0 := by
  ext i
  rw [TruncRing.smul_coeff, TruncRing.zero_coeff, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma card_truncRing_zmod (p m : ℕ) [Fact p.Prime] :
    Fintype.card (TruncRing (ZMod p) m) = p ^ m := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [TruncRing.card_truncRing, ZMod.card p]

private lemma mulLeft_injective_of_isUnit {R : Type*} [CommRing R] {c : R} (hc : IsUnit c) :
    Function.Injective (fun x : R => c * x) := by
  intro x y h
  rcases hc with ⟨u, rfl⟩
  have := congrArg (fun z => ((u⁻¹ : Rˣ) : R) * z) h
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using this

private lemma additiveEnergy_le_card_mul_sq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) :
    additiveEnergy A B ≤ A.card * B.card ^ 2 := by
  rw [additiveEnergy_eq_card_quadruples]
  have hle : (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card ≤
      (A ×ˢ (B ×ˢ B)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1.1, (p.1.2, p.2.2))) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨h11, h12, h22⟩ := hEq
      have h21 : p₁.2.1 = p₂.2.1 := by
        have he1 := hp₁.2
        have he2 := hp₂.2
        rw [h11, h12, h22] at he1
        exact add_right_cancel (he1.symm.trans he2)
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  simpa only [Finset.card_product, sq, mul_assoc] using hle

private lemma proj_card_ge_of_ball_frostman_set
    {p m : ℕ} [Fact p.Prime]
    (B B_good : Finset (TruncRing (ZMod p) m)) (b_star : TruncRing (ZMod p) m)
    (hB_ne : B.Nonempty) (hBgood_sub : B_good ⊆ B)
    (r : ℕ) (hr : r ≤ m) {L_B F : ℝ} (hF : 0 < F)
    (hBgood_card : L_B * (B.card : ℝ) ≤ (B_good.card : ℝ))
    (hB_frost : ∀ x : TruncRing (ZMod p) m,
      ((B ∩ TruncRing.ballTR r hr x).card : ℝ) ≤ F * (B.card : ℝ)) :
    let D : Finset (TruncRing (ZMod p) m) := B_good.image (fun b => b - b_star)
    L_B / F ≤ ((D.image (TruncRing.truncProj r hr)).card : ℝ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro D
  let I : Finset (TruncRing (ZMod p) r) := D.image (TruncRing.truncProj r hr)
  have hD_card : D.card = B_good.card :=
    Finset.card_image_of_injective B_good (fun _ _ h => sub_left_inj.mp h)
  have hpart : D.card = ∑ y ∈ I, (D.filter (fun d => TruncRing.truncProj r hr d = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := I) (f := TruncRing.truncProj r hr)]
    intro d hd
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  have hfib : ∀ y ∈ I, ((D.filter (fun d => TruncRing.truncProj r hr d = y)).card : ℝ) ≤
      F * (B.card : ℝ) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨d₀, hd₀, rfl⟩
    rcases Finset.mem_image.mp hd₀ with ⟨b₀, hb₀, rfl⟩
    have hcard_le : (D.filter (fun d => TruncRing.truncProj r hr d =
        TruncRing.truncProj r hr (b₀ - b_star))).card ≤ (B ∩ TruncRing.ballTR r hr b₀).card := by
      refine Finset.card_le_card_of_injOn (fun d => d + b_star) ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdD, hproj⟩
        rcases Finset.mem_image.mp hdD with ⟨b, hb, rfl⟩
        rw [Finset.mem_coe, Finset.mem_inter, TruncRing.mem_ballTR]
        refine ⟨by simpa only [sub_add_cancel] using hBgood_sub hb, ?_⟩
        dsimp only
        rw [sub_add_cancel]
        have h1 : TruncRing.truncProj r hr b - TruncRing.truncProj r hr b_star =
            TruncRing.truncProj r hr b₀ - TruncRing.truncProj r hr b_star := by
          simpa only [map_sub] using hproj
        exact sub_left_inj.mp h1
      · intro _ _ _ _ h
        exact add_right_cancel h
    exact le_trans (Nat.cast_le.mpr hcard_le) (hB_frost b₀)
  have hsum : (D.card : ℝ) ≤ (I.card : ℝ) * (F * (B.card : ℝ)) := by
    rw [hpart, Nat.cast_sum]
    calc ∑ y ∈ I, ((D.filter (fun d => TruncRing.truncProj r hr d = y)).card : ℝ)
        ≤ ∑ _y ∈ I, (F * (B.card : ℝ)) := Finset.sum_le_sum hfib
      _ = (I.card : ℝ) * (F * (B.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  rw [hD_card] at hsum
  have h1 : L_B * (B.card : ℝ) ≤ ((I.card : ℝ) * F) * (B.card : ℝ) := by
    linarith only [hBgood_card, hsum]
  have h2 : L_B ≤ (I.card : ℝ) * F := le_of_mul_le_mul_right h1 hB_pos
  exact (div_le_iff₀ hF).mpr h2

private lemma proj_card_ge_of_ball_frostman_meas
    {p m : ℕ} [Fact p.Prime]
    (V : AddSubgroup (TruncRing (ZMod p) m))
    (C_fin : Finset (TruncRing (ZMod p) m))
    (hC_V : ∀ c ∈ C_fin, c ∈ V)
    (ν_C : TruncRing (ZMod p) m → ℝ) (hν_nn : ∀ c, 0 ≤ ν_C c)
    (r : ℕ) (hr : r ≤ m) {W F : ℝ} (hF : 0 < F)
    (hW : W ≤ ∑ c ∈ C_fin, ν_C c)
    (hν_frost : ∀ x : TruncRing (ZMod p) m, ∑ c ∈ TruncRing.ballTR r hr x, ν_C c ≤ F) :
    W / F ≤ (((Finset.univ.filter (fun w : TruncRing (ZMod p) m => w ∈ V)).image
      (TruncRing.truncProj r hr)).card : ℝ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let I : Finset (TruncRing (ZMod p) r) := C_fin.image (TruncRing.truncProj r hr)
  have hpart : ∑ c ∈ C_fin, ν_C c =
      ∑ y ∈ I, ∑ c ∈ C_fin.filter (fun c => TruncRing.truncProj r hr c = y), ν_C c := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro c hc
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have hfib : ∀ y ∈ I,
      ∑ c ∈ C_fin.filter (fun c => TruncRing.truncProj r hr c = y), ν_C c ≤ F := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c₀, _, rfl⟩
    have hsub : C_fin.filter (fun c => TruncRing.truncProj r hr c =
        TruncRing.truncProj r hr c₀) ⊆ TruncRing.ballTR r hr c₀ := by
      intro c hc
      rw [TruncRing.mem_ballTR]
      exact (Finset.mem_filter.mp hc).2
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hν_nn c))
      (hν_frost c₀)
  have hsum : W ≤ (I.card : ℝ) * F := by
    calc W ≤ ∑ c ∈ C_fin, ν_C c := hW
      _ = ∑ y ∈ I, ∑ c ∈ C_fin.filter (fun c => TruncRing.truncProj r hr c = y), ν_C c := hpart
      _ ≤ ∑ _y ∈ I, F := Finset.sum_le_sum hfib
      _ = (I.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
  have hI_sub : I ⊆ (Finset.univ.filter (fun w : TruncRing (ZMod p) m => w ∈ V)).image
      (TruncRing.truncProj r hr) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_V c hc⟩, rfl⟩
  have hI_le : (I.card : ℝ) ≤ (((Finset.univ.filter (fun w : TruncRing (ZMod p) m => w ∈ V)).image
      (TruncRing.truncProj r hr)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hI_sub)
  exact le_trans ((div_le_iff₀ hF).mpr hsum) hI_le

private lemma popularSumset_sdiff_card_le_of_spillover
    {m : ℕ} (hm : 1 ≤ m) {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 ≤ σ)
    (S_D S_V S_H : Finset ℕ) (hSD_lt : ∀ k ∈ S_D, k < m)
    (hspill : ∀ k ∈ S_D,
      (((((S_V.image (k + ·)).filter (· < m)) \ S_H).card : ℝ) ≤ 2 * σ * (m : ℝ))) :
    (((popularSumset S_D S_V θ m \ S_H).card : ℝ) ≤ (2 * σ / θ) * (m : ℝ)) := by
  let P : Finset ℕ := popularSumset S_D S_V θ m \ S_H
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlb : (P.card : ℝ) * (θ * (m : ℝ)) ≤ ∑ n ∈ P, (sumRepNat S_D S_V n : ℝ) := by
    calc (P.card : ℝ) * (θ * (m : ℝ))
        = ∑ _n ∈ P, (θ * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ P, (sumRepNat S_D S_V n : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnP := (Finset.mem_sdiff.mp hn).1
          exact (Finset.mem_filter.mp hnP).2
  have hswap : ∑ n ∈ P, sumRepNat S_D S_V n =
      ∑ k ∈ S_D, (P.filter (fun n => k ≤ n ∧ n - k ∈ S_V)).card := by
    unfold sumRepNat
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hfib_le : ∀ k ∈ S_D,
      ((P.filter (fun n => k ≤ n ∧ n - k ∈ S_V)).card : ℝ) ≤ 2 * σ * (m : ℝ) := by
    intro k hk
    have hsub : P.filter (fun n => k ≤ n ∧ n - k ∈ S_V) ⊆
        ((S_V.image (k + ·)).filter (· < m)) \ S_H := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnP, hkn, hnkV⟩
      rcases Finset.mem_sdiff.mp hnP with ⟨hnPop, hnH⟩
      have hnm : n < m := Finset.mem_range.mp (Finset.mem_filter.mp hnPop).1
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_, hnm⟩, hnH⟩
      exact Finset.mem_image.mpr ⟨n - k, hnkV, by omega⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hspill k hk)
  have hSD_card : (S_D.card : ℝ) ≤ (m : ℝ) := by
    have hsub : S_D ⊆ Finset.range m := fun k hk => Finset.mem_range.mpr (hSD_lt k hk)
    exact_mod_cast (le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range]))
  have hub : ∑ n ∈ P, (sumRepNat S_D S_V n : ℝ) ≤ (m : ℝ) * (2 * σ * (m : ℝ)) := by
    have hcast : (∑ n ∈ P, (sumRepNat S_D S_V n : ℝ)) =
        ∑ k ∈ S_D, ((P.filter (fun n => k ≤ n ∧ n - k ∈ S_V)).card : ℝ) := by
      exact_mod_cast hswap
    rw [hcast]
    calc ∑ k ∈ S_D, ((P.filter (fun n => k ≤ n ∧ n - k ∈ S_V)).card : ℝ)
        ≤ ∑ _k ∈ S_D, (2 * σ * (m : ℝ)) := Finset.sum_le_sum hfib_le
      _ = (S_D.card : ℝ) * (2 * σ * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (2 * σ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hSD_card (by positivity)
  have hcomb : (P.card : ℝ) * (θ * (m : ℝ)) ≤ ((2 * σ / θ) * (m : ℝ)) * (θ * (m : ℝ)) := by
    have hrhs : ((2 * σ / θ) * (m : ℝ)) * (θ * (m : ℝ)) = (m : ℝ) * (2 * σ * (m : ℝ)) := by
      field_simp [ne_of_gt hθ]
    linarith only [hlb, hub, hrhs]
  exact le_of_mul_le_mul_right hcomb (mul_pos hθ hm_pos)

/-- **End-to-End Unconditional Single-Scale Energy Bound for Sets** over `TruncRing (ZMod p) m`,
wiring Links 1–4 (`asymmetric_bsg_pfr_torsion` → `weighted_greedy_subgroup_extraction` →
`coset_cs_pair_count` → `sigma_shrinking_greedy_intersection` → `valuation_filtration_card`,
`valuation_filtration_proj_card`, `tree_branching_valuation_lb`, `echelon_spillover_bound` →
`popular_sumset_kneser_mann` + `alphaKneser_left_continuous`). -/
theorem unconditional_single_scale_energy_sets
    {p : ℕ} [Fact p.Prime] {α₀ β γ : ℝ}
    (hα₀_pos : 0 < α₀) (hβ_pos : 0 < β) (hγ_pos : 0 < γ)
    (hα₀_lt : α₀ < min 1 (alphaKneser β γ)) :
    ∃ (η κ ζ : ℝ) (m₀ : ℕ),
      0 < η ∧ 0 < κ ∧ 0 < ζ ∧ ζ ≤ min η (κ / 2) / 2 ∧ 1 ≤ m₀ ∧
      ∀ (m : ℕ), m₀ ≤ m → ∀ (α : ℝ), 0 < α → α ≤ α₀ →
      ∀ (A B : Finset (TruncRing (ZMod p) m)), A.Nonempty → B.Nonempty →
      (A.card : ℝ) ≤ (p : ℝ) ^ ((α + ζ) * (m : ℝ)) →
      (∀ (r : ℕ) (hr : r ≤ m) (x : TruncRing (ZMod p) m),
        ((B ∩ TruncRing.ballTR r hr x).card : ℝ) ≤
          (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ)) * (B.card : ℝ)) →
      ∀ (ν_C : TruncRing (ZMod p) m → ℝ),
      (∀ c, 0 ≤ ν_C c) → (∑ c : TruncRing (ZMod p) m, ν_C c = 1) →
      (∀ c, ¬IsUnit c → ν_C c = 0) →
      (∀ (r : ℕ) (hr : r ≤ m) (x : TruncRing (ZMod p) m),
        ∑ c ∈ TruncRing.ballTR r hr x, ν_C c ≤ (p : ℝ) ^ (ζ * (m : ℝ) - γ * (r : ℝ))) →
      (∑ c ∈ Finset.univ.filter (fun c =>
          (p : ℝ) ^ (-η * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 <
            (additiveEnergy A (B.image (c * ·)) : ℝ)), ν_C c ≤
        (p : ℝ) ^ (-κ * (m : ℝ))) ∧
      (∑ c : TruncRing (ZMod p) m,
          ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ) ≤
        2 * (p : ℝ) ^ (-(min η κ) * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2) := by
  have hp_prime : p.Prime := Fact.out
  have hp_two : 2 ≤ p := hp_prime.two_le
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_two
  -- Acyclic parameter tower (Sections 3.1–3.4)
  set δ : ℝ := min 1 (alphaKneser β γ) - α₀
  have hδ_pos : 0 < δ := sub_pos.mpr hα₀_lt
  obtain ⟨ρ, hρ_pos, hρ_lt_β, hρ_lt_γ, hθ₂_lo⟩ :=
    alphaKneser_left_continuous hβ_pos hγ_pos hα₀_lt
  set θ₂ : ℝ := min 1 (alphaKneser (β - ρ) (γ - ρ))
  have hθ₂_hi : θ₂ ≤ 1 := min_le_left _ _
  have hθ₂_kneser : ∀ D : ℕ, 2 ≤ D →
      θ₂ ≤ ((⌈(β - ρ) * (D : ℝ)⌉₊ : ℝ) + (⌈(γ - ρ) * (D : ℝ)⌉₊ : ℝ) - 1) / (D : ℝ) := by
    intro D hD
    have hβρ : 0 < β - ρ := sub_pos.mpr hρ_lt_β
    have hγρ : 0 < γ - ρ := sub_pos.mpr hρ_lt_γ
    have hle : θ₂ ≤ kneserTerm (β - ρ) (γ - ρ) D :=
      le_trans (min_le_right _ _) (alphaKneser_le_term hβρ hγρ hD)
    have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
    have hc1 : (⌈(β - ρ) * (D : ℝ)⌉ : ℝ) = (⌈(β - ρ) * (D : ℝ)⌉₊ : ℝ) := by
      have hnn : 0 ≤ (β - ρ) * (D : ℝ) := by positivity
      have h1 : (⌈(β - ρ) * (D : ℝ)⌉ : ℤ) = (⌈(β - ρ) * (D : ℝ)⌉₊ : ℤ) :=
        Int.ceil_eq_iff.mpr ⟨by
          have := Nat.ceil_lt_add_one hnn
          push_cast; linarith, by exact_mod_cast Nat.le_ceil ((β - ρ) * (D : ℝ))⟩
      exact_mod_cast h1
    have hc2 : (⌈(γ - ρ) * (D : ℝ)⌉ : ℝ) = (⌈(γ - ρ) * (D : ℝ)⌉₊ : ℝ) := by
      have hnn : 0 ≤ (γ - ρ) * (D : ℝ) := by positivity
      have h1 : (⌈(γ - ρ) * (D : ℝ)⌉ : ℤ) = (⌈(γ - ρ) * (D : ℝ)⌉₊ : ℤ) :=
        Int.ceil_eq_iff.mpr ⟨by
          have := Nat.ceil_lt_add_one hnn
          push_cast; linarith, by exact_mod_cast Nat.le_ceil ((γ - ρ) * (D : ℝ))⟩
      exact_mod_cast h1
    unfold kneserTerm at hle
    rwa [hc1, hc2] at hle
  set η₁D : ℝ := bohrEta1D δ ρ
  have hη₁D_pos : 0 < η₁D := bohrEta1D_pos hδ_pos hρ_pos
  have hη₁D_lt : η₁D < 1 / 4 := bohrEta1D_lt_quarter δ ρ
  set θ_Bohr : ℝ := bohrTheta η₁D
  have hθB_pos : 0 < θ_Bohr := bohrTheta_pos hη₁D_pos hη₁D_lt
  set σ : ℝ := min (δ * θ_Bohr / 64) (min (η₁D / 8) (1 / 4))
  have hσ_pos : 0 < σ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hσ_spill : 2 * σ / θ_Bohr ≤ δ / 32 := by
    have h1 : σ ≤ δ * θ_Bohr / 64 := min_le_left _ _
    rw [div_le_iff₀ hθB_pos]
    linarith
  set J_max : ℕ := Nat.floor (1 / σ) + 1
  have hJ_pos : (0 : ℝ) < (J_max : ℝ) := by positivity
  set τ₁ : ℝ := min (η₁D / (16 * (J_max : ℝ))) (min (δ / 64) (1 / 4))
  have hτ₁_pos : 0 < τ₁ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hJτ₁ : (J_max : ℝ) * τ₁ ≤ η₁D / 16 := by
    have h1 : τ₁ ≤ η₁D / (16 * (J_max : ℝ)) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hJ_pos)
    have hrw : (J_max : ℝ) * (η₁D / (16 * (J_max : ℝ))) = η₁D / 16 := by
      field_simp [ne_of_gt hJ_pos]
    linarith
  have hτ₁_le_η : τ₁ ≤ η₁D / 16 := by
    have hJ1 : (1 : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
    nlinarith
  set T₁ : ℕ := Nat.floor (1 / τ₁)
  set E_pow : ℕ := 2 ^ (T₁ + 1) - 2
  set C_link : ℝ := C_link_torsion p
  have hC_pos : 0 < C_link := by unfold C_link C_link_torsion; positivity
  set D_coeff : ℝ :=
    ((T₁ : ℝ) * ((E_pow : ℝ) + 1) + 2 * (J_max : ℝ) + (E_pow : ℝ) + 4) * C_link
  have hD_pos : 0 < D_coeff := by positivity
  set ε_PFR : ℝ := min (δ / (64 * D_coeff)) (η₁D / (16 * D_coeff))
  have hε_pos : 0 < ε_PFR := lt_min (by positivity) (by positivity)
  have hε_δ : D_coeff * ε_PFR ≤ δ / 64 := by
    have h1 : ε_PFR ≤ δ / (64 * D_coeff) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hD_pos)
    have hrw : D_coeff * (δ / (64 * D_coeff)) = δ / 64 := by field_simp [ne_of_gt hD_pos]
    linarith
  have hε_η : D_coeff * ε_PFR ≤ η₁D / 16 := by
    have h1 : ε_PFR ≤ η₁D / (16 * D_coeff) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hD_pos)
    have hrw : D_coeff * (η₁D / (16 * D_coeff)) = η₁D / 16 := by field_simp [ne_of_gt hD_pos]
    linarith
  set δ_pop : ℝ := ε_PFR / (2 : ℝ) ^ (Nat.ceil (2 / ε_PFR) + 4)
  have hδpop_pos : 0 < δ_pop := by positivity
  set η : ℝ := δ_pop / 16
  have hη_pos : 0 < η := by positivity
  have hη_le_pop : η ≤ δ_pop := by dsimp only [η]; linarith only [hδpop_pos]
  set κ : ℝ := min (δ_pop / 16) (η₁D / 16)
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ_le_η : κ ≤ η₁D / 16 := min_le_right _ _
  set ζ : ℝ := min (min η (κ / 2) / 2) (min (η₁D / 16) (δ / 64))
  have hζ_pos : 0 < ζ :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hζ_le_min : ζ ≤ min η (κ / 2) / 2 := min_le_left _ _
  have hζ_le_η : ζ ≤ η₁D / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hζ_le_δ : ζ ≤ δ / 64 := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Choose m₀ large enough for all asymptotic inequalities
  obtain ⟨m_log, _hm_log1, hm_log⟩ :=
    exists_m0_poly_le_rpow (p := p) 1 (A := 2 * ((Nat.log 2 p + 1 : ℕ) : ℝ)) (c := δ_pop)
      (by positivity) hδpop_pos
  set m_base : ℕ := max (Nat.ceil (3 / δ_pop)) (Nat.ceil (1 / ε_PFR))
  set m_const : ℕ := max (Nat.ceil ((64 * ((T₁ * E_pow : ℕ) : ℝ)) / δ))
    (Nat.ceil ((16 * ((1 + 2 * T₁ + E_pow + J_max : ℕ) : ℝ)) / η₁D))
  set m₀ : ℕ := max 1 (max m_log (max m_base m_const))
  refine ⟨η, κ, ζ, m₀, hη_pos, hκ_pos, hζ_pos, hζ_le_min, le_max_left _ _, ?_⟩
  intro m hm α _hα_pos hα_le A B hAne hBne hA_card hB_frost ν_C hν_nn hν_sum hν_unit hν_frost
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let C_bad : Finset (TruncRing (ZMod p) m) := Finset.univ.filter (fun c =>
    (p : ℝ) ^ (-η * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 <
      (additiveEnergy A (B.image (c * ·)) : ℝ))
  -- First prove the tail bound by contradiction
  have htail : ∑ c ∈ C_bad, ν_C c ≤ (p : ℝ) ^ (-κ * (m : ℝ)) := by
    by_contra hbad_gt
    push Not at hbad_gt
    let C_bad_u : Finset (TruncRing (ZMod p) m) := C_bad.filter (fun c => IsUnit c)
    have hC_bad_u_sum : ∑ c ∈ C_bad_u, ν_C c = ∑ c ∈ C_bad, ν_C c := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      split_ifs with hu
      · rfl
      · exact (hν_unit c hu).symm
    have hC_bad_u_gt : (p : ℝ) ^ (-κ * (m : ℝ)) < ∑ c ∈ C_bad_u, ν_C c := by
      rw [hC_bad_u_sum]; exact hbad_gt
    have hC_bad_u_pos : 0 < ∑ c ∈ C_bad_u, ν_C c :=
      lt_trans (Real.rpow_pos_of_pos hp_pos _) hC_bad_u_gt
    -- Check hypotheses of asymmetric_bsg_pfr_torsion for G = TruncRing (ZMod p) m
    have hcardG : (Fintype.card (TruncRing (ZMod p) m) : ℝ) = (p : ℝ) ^ (m : ℝ) := by
      rw [card_truncRing_zmod p m, Nat.cast_pow, Real.rpow_natCast]
    have hrpowG : ∀ x : ℝ, (Fintype.card (TruncRing (ZMod p) m) : ℝ) ^ x =
        (p : ℝ) ^ (x * (m : ℝ)) := by
      intro x
      rw [hcardG, ← Real.rpow_mul (le_of_lt hp_pos), mul_comm]
    have hM_base : (8 : ℝ) ≤ (Fintype.card (TruncRing (ZMod p) m) : ℝ) ^ δ_pop := by
      rw [hrpowG]
      have h3m : (3 : ℝ) ≤ δ_pop * (m : ℝ) := by
        have h1 : Nat.ceil (3 / δ_pop) ≤ m :=
          le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
        have h2 : 3 / δ_pop ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
        linarith only [(div_le_iff₀ hδpop_pos).mp h2]
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        _ ≤ (p : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) hp_ge2 (by norm_num)
        _ ≤ (p : ℝ) ^ (δ_pop * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) h3m
    have hM_log : (2 * ((Nat.log 2 (Fintype.card (TruncRing (ZMod p) m)) + 1) : ℝ)) ≤
        (Fintype.card (TruncRing (ZMod p) m) : ℝ) ^ δ_pop := by
      rw [hrpowG, card_truncRing_zmod p m]
      have hlog_le : Nat.log 2 (p ^ m) ≤ (Nat.log 2 p + 1) * m := by
        have hlt_p : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
        have hlt_pow : p ^ m < 2 ^ ((Nat.log 2 p + 1) * m) := by
          rw [pow_mul]
          exact Nat.pow_lt_pow_left hlt_p (by omega)
        exact le_of_lt (Nat.log_lt_of_lt_pow (pow_ne_zero m hp_prime.ne_zero) hlt_pow)
      have hlog_r : (2 * ((Nat.log 2 (p ^ m) : ℝ) + 1)) ≤
          2 * ((Nat.log 2 p + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ 1 := by
        have h1 : (Nat.log 2 (p ^ m) : ℝ) ≤ ((Nat.log 2 p + 1 : ℕ) : ℝ) * (m : ℝ) := by
          exact_mod_cast hlog_le
        have h2 : (1 : ℝ) ≤ ((Nat.log 2 p + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos _)
        rw [pow_one]
        nlinarith only [h1, h2]
      have hmlog_le : m_log ≤ m :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
      exact le_trans hlog_r (hm_log m hmlog_le)
    have hpM : (p : ℝ) ≤ (Fintype.card (TruncRing (ZMod p) m) : ℝ) ^ ε_PFR := by
      rw [hrpowG]
      have h1m : (1 : ℝ) ≤ ε_PFR * (m : ℝ) := by
        have h1 : Nat.ceil (1 / ε_PFR) ≤ m :=
          le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
        have h2 : 1 / ε_PFR ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
        linarith only [(div_le_iff₀ hε_pos).mp h2]
      calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ (ε_PFR * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) h1m
    -- Link 1 Step 2: Apply asymmetric_bsg_pfr_torsion to every c ∈ C_bad_u
    have hstep2 : ∀ c ∈ C_bad_u,
        ∃ (K_c : AddSubgroup (TruncRing (ZMod p) m)) (A'_c B'_c : Finset (TruncRing (ZMod p) m)),
          A'_c ⊆ A ∧
          (p : ℝ) ^ (-(C_link * ε_PFR * (m : ℝ))) * (A.card : ℝ) ≤ (A'_c.card : ℝ) ∧
          ((A'_c + (K_c : Set (TruncRing (ZMod p) m)).toFinset).card : ℝ) ≤
            (p : ℝ) ^ (C_link * ε_PFR * (m : ℝ)) * (A'_c.card : ℝ) ∧
          B'_c ⊆ B ∧ B'_c.Nonempty ∧
          (p : ℝ) ^ (-(C_link * ε_PFR * (m : ℝ))) * (B.card : ℝ) ≤ (B'_c.card : ℝ) ∧
          (∀ b₁ ∈ B'_c, ∀ b₂ ∈ B'_c, c * (b₁ - b₂) ∈ K_c) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcBad, hcu⟩
      have hEc : (p : ℝ) ^ (-η * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 <
          (additiveEnergy A (B.image (c * ·)) : ℝ) := (Finset.mem_filter.mp hcBad).2
      have hinj : Function.Injective (fun x : TruncRing (ZMod p) m => c * x) :=
        mulLeft_injective_of_isUnit hcu
      have hBc_card : (B.image (c * ·)).card = B.card :=
        Finset.card_image_of_injective B hinj
      have henergy : (Fintype.card (TruncRing (ZMod p) m) : ℝ) ^ (-δ_pop) *
          (A.card : ℝ) * ((B.image (c * ·)).card : ℝ) ^ 2 ≤
          (additiveEnergy A (B.image (c * ·)) : ℝ) := by
        rw [hrpowG, hBc_card]
        have hpow_le : (p : ℝ) ^ (-δ_pop * (m : ℝ)) ≤ (p : ℝ) ^ (-η * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (by nlinarith)
        have hmul := mul_le_mul_of_nonneg_right hpow_le
          (by positivity : 0 ≤ (A.card : ℝ) * (B.card : ℝ) ^ 2)
        linarith only [hmul, hEc]
      obtain ⟨K_c, A'_c, z_c, hA'_sub, _, hA'_sz, hA'_K, _, hBimg_ne, hBimg_sz, hBimg_diff⟩ :=
        asymmetric_bsg_pfr_torsion hp_two truncRing_torsion A (B.image (c * ·)) hAne
          (hBne.image _) hε_pos hM_base hM_log hpM henergy
      let B'_c : Finset (TruncRing (ZMod p) m) := B.filter (fun b => c * b - z_c ∈ K_c)
      have hBimg_eq : B'_c.image (c * ·) = (B.image (c * ·)).filter (fun y => y - z_c ∈ K_c) := by
        ext y
        simp only [B'_c, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨b, ⟨hbB, hbK⟩, rfl⟩
          exact ⟨⟨b, hbB, rfl⟩, hbK⟩
        · rintro ⟨⟨b, hbB, rfl⟩, hbK⟩
          exact ⟨b, ⟨hbB, hbK⟩, rfl⟩
      have hB'_card : B'_c.card = ((B.image (c * ·)).filter (fun y => y - z_c ∈ K_c)).card := by
        rw [← hBimg_eq, Finset.card_image_of_injective B'_c hinj]
      have hB'_ne : B'_c.Nonempty := by
        rw [← Finset.card_pos, hB'_card]
        exact Finset.card_pos.mpr hBimg_ne
      refine ⟨K_c, A'_c, B'_c, hA'_sub, ?_, ?_, Finset.filter_subset _ _, hB'_ne, ?_, ?_⟩
      · simpa only [hrpowG, neg_mul] using hA'_sz
      · simpa only [hrpowG, mul_assoc] using hA'_K
      · rw [hB'_card]
        simpa only [hrpowG, hBc_card, neg_mul] using hBimg_sz
      · intro b₁ hb₁ b₂ hb₂
        have h1 : c * b₁ ∈ (B.image (c * ·)).filter (fun y => y - z_c ∈ K_c) := by
          rw [← hBimg_eq]; exact Finset.mem_image_of_mem _ hb₁
        have h2 : c * b₂ ∈ (B.image (c * ·)).filter (fun y => y - z_c ∈ K_c) := by
          rw [← hBimg_eq]; exact Finset.mem_image_of_mem _ hb₂
        have hsub : c * (b₁ - b₂) = c * b₁ - c * b₂ := by ring
        rw [hsub]
        exact hBimg_diff (c * b₁) h1 (c * b₂) h2
    -- Extract families K_fam, A'_fam, B'_fam via Classical.choose
    let K_fam : TruncRing (ZMod p) m → AddSubgroup (TruncRing (ZMod p) m) :=
      fun c => if hc : c ∈ C_bad_u then (hstep2 c hc).choose else ⊥
    let A'_fam : TruncRing (ZMod p) m → Finset (TruncRing (ZMod p) m) :=
      fun c => if hc : c ∈ C_bad_u then (hstep2 c hc).choose_spec.choose else ∅
    let B'_fam : TruncRing (ZMod p) m → Finset (TruncRing (ZMod p) m) :=
      fun c => if hc : c ∈ C_bad_u then (hstep2 c hc).choose_spec.choose_spec.choose else ∅
    have hfam_spec : ∀ c ∈ C_bad_u,
        A'_fam c ⊆ A ∧
        (p : ℝ) ^ (-(C_link * ε_PFR * (m : ℝ))) * (A.card : ℝ) ≤ ((A'_fam c).card : ℝ) ∧
        ((A'_fam c + (K_fam c : Set (TruncRing (ZMod p) m)).toFinset).card : ℝ) ≤
          (p : ℝ) ^ (C_link * ε_PFR * (m : ℝ)) * ((A'_fam c).card : ℝ) ∧
        B'_fam c ⊆ B ∧ (B'_fam c).Nonempty ∧
        (p : ℝ) ^ (-(C_link * ε_PFR * (m : ℝ))) * (B.card : ℝ) ≤ ((B'_fam c).card : ℝ) ∧
        (∀ b₁ ∈ B'_fam c, ∀ b₂ ∈ B'_fam c, c * (b₁ - b₂) ∈ K_fam c) := by
      intro c hc
      simp only [K_fam, A'_fam, B'_fam, hc, ↓reduceDIte]
      exact (hstep2 c hc).choose_spec.choose_spec.choose_spec
    -- Link 1 Step 3: Weighted greedy subgroup extraction
    set δ₁ : ℝ := (p : ℝ) ^ (-(C_link * ε_PFR * (m : ℝ)))
    set M₁ : ℝ := (p : ℝ) ^ (C_link * ε_PFR * (m : ℝ))
    have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos hp_pos _
    have hδ₁_le1 : δ₁ ≤ 1 := by
      calc δ₁ ≤ (p : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (neg_nonpos.mpr (by positivity))
        _ = 1 := Real.rpow_zero _
    have hM₁_ge1 : 1 ≤ M₁ := by
      calc (1 : ℝ) = (p : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ M₁ := Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (by positivity)
    have hMG2 : 2 ≤ Fintype.card (TruncRing (ZMod p) m) := by
      rw [card_truncRing_zmod p m]
      exact le_trans hp_two (Nat.le_self_pow (by omega) p)
    obtain ⟨H, C_tilde, hCtilde_sub, hCtilde_wt, hCtilde_join, hH_card_ub⟩ :=
      weighted_greedy_subgroup_extraction hMG2 A hAne C_bad_u ν_C
        (fun c _ => hν_nn c) hC_bad_u_pos K_fam A'_fam
        (fun c hc => (hfam_spec c hc).1) δ₁ M₁ hδ₁_pos hδ₁_le1 hM₁_ge1
        (fun c hc => (hfam_spec c hc).2.1) (fun c hc => (hfam_spec c hc).2.2.1)
        τ₁ hτ₁_pos
    -- Link 1 Step 4: Coset Cauchy-Schwarz pair count for every c ∈ C_tilde
    set τ_pair : ℝ := C_link * ε_PFR + τ₁ / 2
    have hpair : ∀ c ∈ C_tilde,
        (p : ℝ) ^ (-2 * τ_pair * (m : ℝ)) * (B.card : ℝ) ^ 2 ≤
          (((B ×ˢ B).filter (fun q => c * (q.1 - q.2) ∈ H)).card : ℝ) := by
      intro c hc
      have hc_u : c ∈ C_bad_u := hCtilde_sub hc
      have hcu : IsUnit c := (Finset.mem_filter.mp hc_u).2
      have hspec := hfam_spec c hc_u
      have hjoin_c : (Fintype.card ↥(H ⊔ K_fam c) : ℝ) ≤
          (p : ℝ) ^ (τ₁ * (m : ℝ)) * (Fintype.card H : ℝ) := by
        have h1 := hCtilde_join c hc
        rwa [hrpowG] at h1
      have hcs := coset_cs_pair_count H (K_fam c) B (B'_fam c) hspec.2.2.2.1 hspec.2.2.2.2.1
        c hcu hspec.2.2.2.2.2.2 (Real.rpow_pos_of_pos hp_pos _) hjoin_c
      have hsq : ((p : ℝ) ^ (-(C_link * ε_PFR * (m : ℝ))) * (B.card : ℝ)) ^ 2 ≤
          ((B'_fam c).card : ℝ) ^ 2 := by
        have hnn : 0 ≤ (p : ℝ) ^ (-(C_link * ε_PFR * (m : ℝ))) * (B.card : ℝ) := by positivity
        gcongr
        exact hspec.2.2.2.2.2.1
      have hdiv : ((p : ℝ) ^ (-(C_link * ε_PFR * (m : ℝ))) * (B.card : ℝ)) ^ 2 /
          (p : ℝ) ^ (τ₁ * (m : ℝ)) = (p : ℝ) ^ (-2 * τ_pair * (m : ℝ)) * (B.card : ℝ) ^ 2 := by
        have hpow2 : ((p : ℝ) ^ (-(C_link * ε_PFR * (m : ℝ)))) ^ 2 =
            (p : ℝ) ^ (-2 * C_link * ε_PFR * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; push_cast; ring
        rw [mul_pow, hpow2, mul_div_right_comm, ← Real.rpow_sub hp_pos]
        congr 2; dsimp only [τ_pair]; ring
      rw [← hdiv]
      exact le_trans (div_le_div_of_nonneg_right hsq (le_of_lt (Real.rpow_pos_of_pos hp_pos _))) hcs
    -- Link 2: σ-shrinking greedy intersection
    have hCtilde_pos : 0 < ∑ c ∈ C_tilde, ν_C c := by
      have hpos_fac : 0 < (1 / 2 : ℝ) * (4 : ℝ) ^ (-(T₁ : ℤ)) *
          (δ₁ / 2) ^ E_pow * (∑ c ∈ C_bad_u, ν_C c) := by
        have h4 : 0 < (4 : ℝ) ^ (-(T₁ : ℤ)) := zpow_pos (by norm_num) _
        have hd : 0 < (δ₁ / 2) ^ E_pow := pow_pos (by positivity) _
        positivity
      exact lt_of_lt_of_le hpos_fac hCtilde_wt
    obtain ⟨j_out, V, C_fin, b_star, B_good, hj_lt, hCfin_sub, hCfin_V, hCfin_wt,
        _hb_star, hBgood_sub, hBgood_card, hBgood_exp⟩ :=
      sigma_shrinking_greedy_intersection H B hBne C_tilde ν_C
        (fun c _ => hν_nn c) hCtilde_pos σ τ_pair hσ_pos hpair
    -- Link 3a: Upper bound on |valSet H|
    have hvalH_ub : ((valSet H).card : ℝ) ≤ (α₀ + δ / 16) * (m : ℝ) := by
      have hM_div_rho : M₁ / (δ₁ / 2) ^ E_pow =
          (2 : ℝ) ^ E_pow * (p : ℝ) ^ (((E_pow : ℝ) + 1) * C_link * ε_PFR * (m : ℝ)) := by
        have hdpow : (δ₁ / 2) ^ E_pow =
            (p : ℝ) ^ (-((E_pow : ℝ) * C_link * ε_PFR * (m : ℝ))) / (2 : ℝ) ^ E_pow := by
          rw [div_pow]
          congr 1
          dsimp only [δ₁]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
          congr 1; ring
        rw [hdpow, div_div_eq_mul_div, mul_comm M₁, mul_div_assoc]
        congr 1
        dsimp only [M₁]
        rw [← Real.rpow_sub hp_pos]
        congr 1; ring
      have hpowT : (M₁ / (δ₁ / 2) ^ E_pow) ^ T₁ ≤
          (p : ℝ) ^ ((δ / 64 + (T₁ : ℝ) * ((E_pow : ℝ) + 1) * C_link * ε_PFR) * (m : ℝ)) := by
        rw [hM_div_rho, mul_pow, ← pow_mul]
        have h2pow : (2 : ℝ) ^ (E_pow * T₁) ≤ (p : ℝ) ^ ((δ / 64) * (m : ℝ)) := by
          have hm_c : Nat.ceil ((64 * ((T₁ * E_pow : ℕ) : ℝ)) / δ) ≤ m :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
          have h1 : (64 * ((T₁ * E_pow : ℕ) : ℝ)) / δ ≤ (m : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast hm_c)
          have h2 : ((E_pow * T₁ : ℕ) : ℝ) ≤ (δ / 64) * (m : ℝ) := by
            have h3 := (div_le_iff₀ hδ_pos).mp h1
            have hcomm : E_pow * T₁ = T₁ * E_pow := mul_comm _ _
            rw [hcomm]; linarith only [h3]
          calc (2 : ℝ) ^ (E_pow * T₁)
              ≤ (p : ℝ) ^ (E_pow * T₁) := pow_le_pow_left₀ (by norm_num) hp_ge2 _
            _ = (p : ℝ) ^ ((E_pow * T₁ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (p : ℝ) ^ ((δ / 64) * (m : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) h2
        have hrpow_T : ((p : ℝ) ^ (((E_pow : ℝ) + 1) * C_link * ε_PFR * (m : ℝ))) ^ T₁ =
            (p : ℝ) ^ (((T₁ : ℝ) * ((E_pow : ℝ) + 1) * C_link * ε_PFR) * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; ring
        rw [hrpow_T]
        calc (2 : ℝ) ^ (E_pow * T₁) *
              (p : ℝ) ^ (((T₁ : ℝ) * ((E_pow : ℝ) + 1) * C_link * ε_PFR) * (m : ℝ))
            ≤ (p : ℝ) ^ ((δ / 64) * (m : ℝ)) *
              (p : ℝ) ^ (((T₁ : ℝ) * ((E_pow : ℝ) + 1) * C_link * ε_PFR) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right h2pow (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
          _ = (p : ℝ) ^ ((δ / 64 + (T₁ : ℝ) * ((E_pow : ℝ) + 1) * C_link * ε_PFR) * (m : ℝ)) := by
              rw [← Real.rpow_add hp_pos]; congr 1; ring
      have hH_rpow : (p : ℝ) ^ ((valSet H).card : ℝ) ≤ (p : ℝ) ^ ((α₀ + δ / 16) * (m : ℝ)) := by
        have hH_eq : (Fintype.card H : ℝ) = (p : ℝ) ^ ((valSet H).card : ℝ) := by
          rw [valuation_filtration_card H, Nat.cast_pow, Real.rpow_natCast]
        rw [← hH_eq]
        have hT_eps : (T₁ : ℝ) * ((E_pow : ℝ) + 1) * C_link * ε_PFR ≤ δ / 64 := by
          have hsub : (T₁ : ℝ) * ((E_pow : ℝ) + 1) * C_link ≤ D_coeff := by
            dsimp only [D_coeff]
            have hnn : 0 ≤ (2 * (J_max : ℝ) + (E_pow : ℝ) + 4) * C_link := by positivity
            linarith only [hnn]
          nlinarith only [hsub, hε_δ, hε_pos]
        calc (Fintype.card H : ℝ)
            ≤ (A.card : ℝ) * (M₁ / (δ₁ / 2) ^ E_pow) ^ T₁ := hH_card_ub
          _ ≤ (p : ℝ) ^ ((α + ζ) * (m : ℝ)) *
              (p : ℝ) ^ ((δ / 64 + (T₁ : ℝ) * ((E_pow : ℝ) + 1) * C_link * ε_PFR) * (m : ℝ)) :=
              mul_le_mul hA_card hpowT (by positivity) (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
          _ = (p : ℝ) ^ ((α + ζ + δ / 64 + (T₁ : ℝ) * ((E_pow : ℝ) + 1) * C_link * ε_PFR) * (m : ℝ)) := by
              rw [← Real.rpow_add hp_pos]; congr 1; ring
          _ ≤ (p : ℝ) ^ ((α₀ + δ / 16) * (m : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1)
                (mul_le_mul_of_nonneg_right (by linarith only [hα_le, hζ_le_δ, hT_eps, hδ_pos]) (le_of_lt hm_pos))
      exact (Real.rpow_le_rpow_left_iff hp_gt1).mp hH_rpow
    -- Link 3b: Prefix lower bound on diffValSet D
    let D : Finset (TruncRing (ZMod p) m) := B_good.image (fun b => b - b_star)
    have hSD_lt : ∀ k ∈ diffValSet D, k < m := by
      intro k hk
      rcases (mem_diffValSet D k).mp hk with ⟨d₁, _, d₂, _, hne, rfl⟩
      exact (TruncRing.valIndex_lt_iff_ne_zero (d₁ - d₂)).mpr (sub_ne_zero.mpr hne)
    have hSV_lt : ∀ k ∈ valSet V, k < m := fun _ hk => valSet_lt_m V hk
    have hm_c2 : ((1 + 2 * T₁ + E_pow + J_max : ℕ) : ℝ) ≤ (η₁D / 16) * (m : ℝ) := by
      have hm_c : Nat.ceil ((16 * ((1 + 2 * T₁ + E_pow + J_max : ℕ) : ℝ)) / η₁D) ≤ m :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
      have h1 : (16 * ((1 + 2 * T₁ + E_pow + J_max : ℕ) : ℝ)) / η₁D ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hm_c)
      have h2 := (div_le_iff₀ hη₁D_pos).mp h1
      linarith only [h2]
    have hSD_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
        β * (r : ℝ) - η₁D * (m : ℝ) ≤ (((diffValSet D).filter (· < r)).card : ℝ) := by
      intro r _ hrm
      have hproj_lb := proj_card_ge_of_ball_frostman_set B B_good b_star hBne hBgood_sub
        r hrm (Real.rpow_pos_of_pos hp_pos _) hBgood_card (hB_frost r hrm)
      have htree : ((D.image (TruncRing.truncProj r hrm)).card : ℝ) ≤
          (p : ℝ) ^ (((diffValSet D).filter (· < r)).card : ℝ) := by
        rw [Real.rpow_natCast, ← Nat.cast_pow]
        exact_mod_cast tree_branching_valuation_lb D r hrm
      have hhalf_ge : (p : ℝ) ^ (-(η₁D / 16) * (m : ℝ)) ≤ (1 / 2 : ℝ) := by
        have h1_le : (1 : ℝ) ≤ (η₁D / 16) * (m : ℝ) := by
          have hnat : (1 : ℝ) ≤ ((1 + 2 * T₁ + E_pow + J_max : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ 1 + 2 * T₁ + E_pow + J_max)
          linarith only [hnat, hm_c2]
        calc (p : ℝ) ^ (-(η₁D / 16) * (m : ℝ))
            ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (by linarith only [h1_le])
          _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp_ge2
          _ = 1 / 2 := by norm_num
      have h2C_eps : 2 * C_link * ε_PFR ≤ η₁D / 16 := by
        have hsub : 2 * C_link ≤ D_coeff := by
          dsimp only [D_coeff]
          have hnn : 0 ≤ ((T₁ : ℝ) * ((E_pow : ℝ) + 1) + 2 * (J_max : ℝ) + (E_pow : ℝ) + 2) * C_link := by positivity
          linarith only [hnn]
        nlinarith only [hsub, hε_η, hε_pos]
      have hrpow_lb : (p : ℝ) ^ (β * (r : ℝ) - η₁D * (m : ℝ)) ≤
          ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ))) /
            (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ)) := by
        have h1 : (p : ℝ) ^ (-(η₁D / 16) * (m : ℝ)) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ)) /
            (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ)) ≤
            ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ))) /
            (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ)) := by
          have hpos1 := Real.rpow_pos_of_pos hp_pos (-2 * τ_pair * (m : ℝ))
          have hpos2 := Real.rpow_pos_of_pos hp_pos (ζ * (m : ℝ) - β * (r : ℝ))
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hhalf_ge (le_of_lt hpos1)) (le_of_lt hpos2)
        have h2 : (p : ℝ) ^ (-(η₁D / 16) * (m : ℝ)) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ)) /
            (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ)) =
            (p : ℝ) ^ (β * (r : ℝ) - (η₁D / 16 + 2 * τ_pair + ζ) * (m : ℝ)) := by
          rw [← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos]
          congr 1; ring
        rw [h2] at h1
        have hexp : β * (r : ℝ) - η₁D * (m : ℝ) ≤
            β * (r : ℝ) - (η₁D / 16 + 2 * τ_pair + ζ) * (m : ℝ) := by
          have hτp : 2 * τ_pair = 2 * C_link * ε_PFR + τ₁ := by dsimp only [τ_pair]; ring
          have hsum_le : η₁D / 16 + 2 * τ_pair + ζ ≤ η₁D := by
            linarith only [hτp, h2C_eps, hτ₁_le_η, hζ_le_η, hη₁D_pos]
          nlinarith only [hsum_le, hm_pos]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp) h1
      exact (Real.rpow_le_rpow_left_iff hp_gt1).mp (le_trans hrpow_lb (le_trans hproj_lb htree))
    -- Link 3c: Prefix lower bound on valSet V
    have hSV_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
        γ * (r : ℝ) - η₁D * (m : ℝ) ≤ (((valSet V).filter (· < r)).card : ℝ) := by
      intro r _ hrm
      -- Lower bound on ∑ c ∈ C_fin, ν_C c
      have hCfin_lb : (p : ℝ) ^ (-(η₁D / 16 + 2 * (J_max : ℝ) * τ_pair +
          (E_pow : ℝ) * C_link * ε_PFR + κ) * (m : ℝ)) ≤ ∑ c ∈ C_fin, ν_C c := by
        have hstep_j : ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ))) ^ J_max ≤
            ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ))) ^ j_out := by
          have hle1 : (1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ)) ≤ 1 := by
            have h1 : (p : ℝ) ^ (-2 * τ_pair * (m : ℝ)) ≤ 1 := by
              have hτp_nn : 0 ≤ τ_pair := by dsimp only [τ_pair]; positivity
              calc (p : ℝ) ^ (-2 * τ_pair * (m : ℝ))
                  ≤ (p : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1)
                      (by nlinarith only [hτp_nn, hm_pos])
                _ = 1 := Real.rpow_zero _
            linarith only [h1]
          exact pow_le_pow_of_le_one (by positivity) hle1 (le_of_lt hj_lt)
        have hwt1 : ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ))) ^ J_max *
            ((1 / 2 : ℝ) * (4 : ℝ) ^ (-(T₁ : ℤ)) * (δ₁ / 2) ^ E_pow * (p : ℝ) ^ (-κ * (m : ℝ))) ≤
            ∑ c ∈ C_fin, ν_C c := by
          have h1 : (1 / 2 : ℝ) * (4 : ℝ) ^ (-(T₁ : ℤ)) * (δ₁ / 2) ^ E_pow *
              (p : ℝ) ^ (-κ * (m : ℝ)) ≤ ∑ c ∈ C_tilde, ν_C c := by
            have hfac_nn : 0 ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ (-(T₁ : ℤ)) * (δ₁ / 2) ^ E_pow := by
              have h4 : 0 ≤ (4 : ℝ) ^ (-(T₁ : ℤ)) := le_of_lt (zpow_pos (by norm_num) _)
              have hd : 0 ≤ (δ₁ / 2) ^ E_pow := le_of_lt (pow_pos (by positivity) _)
              positivity
            exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt hC_bad_u_gt) hfac_nn) hCtilde_wt
          calc ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ))) ^ J_max *
                ((1 / 2 : ℝ) * (4 : ℝ) ^ (-(T₁ : ℤ)) * (δ₁ / 2) ^ E_pow * (p : ℝ) ^ (-κ * (m : ℝ)))
              ≤ ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ))) ^ j_out *
                (∑ c ∈ C_tilde, ν_C c) :=
                mul_le_mul hstep_j h1 (by positivity) (by positivity)
            _ ≤ ∑ c ∈ C_fin, ν_C c := hCfin_wt
        have hconst_pow : (p : ℝ) ^ (-(η₁D / 16) * (m : ℝ)) ≤
            ((2 : ℝ) ^ (1 + 2 * T₁ + E_pow + J_max))⁻¹ := by
          calc (p : ℝ) ^ (-(η₁D / 16) * (m : ℝ))
              ≤ (p : ℝ) ^ (-((1 + 2 * T₁ + E_pow + J_max : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (by linarith only [hm_c2])
            _ = ((p : ℝ) ^ (1 + 2 * T₁ + E_pow + J_max))⁻¹ := by
                rw [Real.rpow_neg (le_of_lt hp_pos), Real.rpow_natCast]
            _ ≤ ((2 : ℝ) ^ (1 + 2 * T₁ + E_pow + J_max))⁻¹ :=
                inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hp_ge2 _)
        have hrew : ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ_pair * (m : ℝ))) ^ J_max *
            ((1 / 2 : ℝ) * (4 : ℝ) ^ (-(T₁ : ℤ)) * (δ₁ / 2) ^ E_pow * (p : ℝ) ^ (-κ * (m : ℝ))) =
            ((2 : ℝ) ^ (1 + 2 * T₁ + E_pow + J_max))⁻¹ *
              (p : ℝ) ^ (-(2 * (J_max : ℝ) * τ_pair + (E_pow : ℝ) * C_link * ε_PFR + κ) * (m : ℝ)) := by
          have h4eq : (4 : ℝ) ^ (-(T₁ : ℤ)) = ((2 : ℝ) ^ (2 * T₁))⁻¹ := by
            rw [zpow_neg, zpow_natCast, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          have hJpow : ((p : ℝ) ^ (-2 * τ_pair * (m : ℝ))) ^ J_max =
              (p : ℝ) ^ (-(2 * (J_max : ℝ) * τ_pair * (m : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; ring
          have hEpow : δ₁ ^ E_pow = (p : ℝ) ^ (-((E_pow : ℝ) * C_link * ε_PFR * (m : ℝ))) := by
            dsimp only [δ₁]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; ring
          rw [mul_pow, div_pow, div_pow, one_pow, h4eq, hJpow, hEpow]
          have h2split : ((2 : ℝ) ^ (1 + 2 * T₁ + E_pow + J_max))⁻¹ =
              1 / (2 : ℝ) ^ J_max * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * T₁))⁻¹ * ((2 : ℝ) ^ E_pow)⁻¹) := by
            simp only [one_div]
            rw [← mul_inv, ← mul_inv, ← mul_inv]
            congr 1; rw [pow_add, pow_add, pow_add, pow_one]; ring
          have hpsplit :
              (p : ℝ) ^ (-(2 * (J_max : ℝ) * τ_pair + (E_pow : ℝ) * C_link * ε_PFR + κ) * (m : ℝ)) =
              (p : ℝ) ^ (-(2 * (J_max : ℝ) * τ_pair * (m : ℝ))) *
              ((p : ℝ) ^ (-((E_pow : ℝ) * C_link * ε_PFR * (m : ℝ))) * (p : ℝ) ^ (-κ * (m : ℝ))) := by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
          rw [h2split, hpsplit]
          ring
        rw [hrew] at hwt1
        have hcomb : (p : ℝ) ^ (-(η₁D / 16 + 2 * (J_max : ℝ) * τ_pair +
            (E_pow : ℝ) * C_link * ε_PFR + κ) * (m : ℝ)) =
            (p : ℝ) ^ (-(η₁D / 16) * (m : ℝ)) *
            (p : ℝ) ^ (-(2 * (J_max : ℝ) * τ_pair + (E_pow : ℝ) * C_link * ε_PFR + κ) * (m : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; congr 1; ring
        rw [hcomb]
        exact le_trans (mul_le_mul_of_nonneg_right hconst_pow
          (le_of_lt (Real.rpow_pos_of_pos hp_pos _))) hwt1
      have hproj_V := proj_card_ge_of_ball_frostman_meas V C_fin hCfin_V ν_C hν_nn
        r hrm (Real.rpow_pos_of_pos hp_pos _) hCfin_lb (hν_frost r hrm)
      rw [valuation_filtration_proj_card V r hrm, Nat.cast_pow, ← Real.rpow_natCast] at hproj_V
      have h2J_eps : 2 * (J_max : ℝ) * C_link * ε_PFR ≤ η₁D / 16 := by
        have hsub : 2 * (J_max : ℝ) * C_link ≤ D_coeff := by
          dsimp only [D_coeff]
          have hnn : 0 ≤ ((T₁ : ℝ) * ((E_pow : ℝ) + 1) + (E_pow : ℝ) + 4) * C_link := by positivity
          linarith only [hnn]
        nlinarith only [hsub, hε_η, hε_pos]
      have hE_eps : (E_pow : ℝ) * C_link * ε_PFR ≤ η₁D / 16 := by
        have hsub : (E_pow : ℝ) * C_link ≤ D_coeff := by
          dsimp only [D_coeff]
          have hnn : 0 ≤ ((T₁ : ℝ) * ((E_pow : ℝ) + 1) + 2 * (J_max : ℝ) + 4) * C_link := by positivity
          linarith only [hnn]
        nlinarith only [hsub, hε_η, hε_pos]
      have hdiv_eq : (p : ℝ) ^ (-(η₁D / 16 + 2 * (J_max : ℝ) * τ_pair +
            (E_pow : ℝ) * C_link * ε_PFR + κ) * (m : ℝ)) /
            (p : ℝ) ^ (ζ * (m : ℝ) - γ * (r : ℝ)) =
          (p : ℝ) ^ (γ * (r : ℝ) - (η₁D / 16 + 2 * (J_max : ℝ) * τ_pair +
            (E_pow : ℝ) * C_link * ε_PFR + κ + ζ) * (m : ℝ)) := by
        rw [← Real.rpow_sub hp_pos]; congr 1; ring
      rw [hdiv_eq] at hproj_V
      have hexp : γ * (r : ℝ) - η₁D * (m : ℝ) ≤
          γ * (r : ℝ) - (η₁D / 16 + 2 * (J_max : ℝ) * τ_pair +
            (E_pow : ℝ) * C_link * ε_PFR + κ + ζ) * (m : ℝ) := by
        have h2Jτp : 2 * (J_max : ℝ) * τ_pair = 2 * (J_max : ℝ) * C_link * ε_PFR + (J_max : ℝ) * τ₁ := by
          dsimp only [τ_pair]; ring
        have hsum_le : η₁D / 16 + 2 * (J_max : ℝ) * τ_pair +
            (E_pow : ℝ) * C_link * ε_PFR + κ + ζ ≤ η₁D := by
          linarith only [h2Jτp, h2J_eps, hJτ₁, hE_eps, hκ_le_η, hζ_le_η, hη₁D_pos]
        nlinarith only [hsum_le, hm_pos]
      exact (Real.rpow_le_rpow_left_iff hp_gt1).mp
        (le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp) hproj_V)
    -- Link 3d: Echelon spillover + double-counting popular sumset
    have hD_exp : ∀ d ∈ D,
        (Fintype.card ↥(V.map (AddMonoidHom.mulLeft d) ⊔ H) : ℝ) ≤
          (p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card H : ℝ) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨b, hb, rfl⟩
      exact hBgood_exp b hb
    have hspill := echelon_spillover_bound H V D σ hD_exp
    have hpop_sdiff : (((popularSumset (diffValSet D) (valSet V) θ_Bohr m \ valSet H).card : ℝ)) ≤
        (δ / 32) * (m : ℝ) := by
      have h1 := popularSumset_sdiff_card_le_of_spillover hm1 hθB_pos (le_of_lt hσ_pos)
        (diffValSet D) (valSet V) (valSet H) hSD_lt hspill
      exact le_trans h1 (mul_le_mul_of_nonneg_right hσ_spill (le_of_lt hm_pos))
    have hpop_ub : ((popularSumset (diffValSet D) (valSet V) θ_Bohr m).card : ℝ) ≤
        (α₀ + 3 * δ / 32) * (m : ℝ) := by
      have hsub : popularSumset (diffValSet D) (valSet V) θ_Bohr m ⊆
          valSet H ∪ (popularSumset (diffValSet D) (valSet V) θ_Bohr m \ valSet H) := by
        intro x hx
        by_cases hxH : x ∈ valSet H
        · exact Finset.mem_union_left _ hxH
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxH⟩)
      have hcard_nat : (popularSumset (diffValSet D) (valSet V) θ_Bohr m).card ≤
          (valSet H).card + (popularSumset (diffValSet D) (valSet V) θ_Bohr m \ valSet H).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hcard_r : ((popularSumset (diffValSet D) (valSet V) θ_Bohr m).card : ℝ) ≤
          ((valSet H).card : ℝ) +
          ((popularSumset (diffValSet D) (valSet V) θ_Bohr m \ valSet H).card : ℝ) := by
        exact_mod_cast hcard_nat
      linarith only [hcard_r, hvalH_ub, hpop_sdiff]
    -- Link 4: Contradiction via popular_sumset_kneser_mann
    have hpop_lb := popular_sumset_kneser_mann m hm1 α₀ β γ δ ρ θ₂
      (le_of_lt hα₀_pos) hδ_pos hρ_pos hρ_lt_β hρ_lt_γ hθ₂_lo hθ₂_hi hθ₂_kneser
      (diffValSet D) (valSet V) hSD_lt hSV_lt hSD_pref hSV_pref
    nlinarith only [hpop_ub, hpop_lb, hδ_pos, hm_pos]
  -- Deduce the average energy bound from the tail bound
  refine ⟨htail, ?_⟩
  let C_good : Finset (TruncRing (ZMod p) m) := Finset.univ.filter (fun c =>
    ¬ ((p : ℝ) ^ (-η * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 <
        (additiveEnergy A (B.image (c * ·)) : ℝ)))
  have hsplit : ∑ c : TruncRing (ZMod p) m, ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ) =
      (∑ c ∈ C_bad, ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ)) +
      (∑ c ∈ C_good, ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have htriv : ∀ c : TruncRing (ZMod p) m,
      (additiveEnergy A (B.image (c * ·)) : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) ^ 2 := by
    intro c
    have h1 := additiveEnergy_le_card_mul_sq A (B.image (c * ·))
    have h2 : (B.image (c * ·)).card ≤ B.card := Finset.card_image_le
    have h3 : A.card * (B.image (c * ·)).card ^ 2 ≤ A.card * B.card ^ 2 :=
      Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left h2 2)
    exact_mod_cast le_trans h1 h3
  have hpart_bad : ∑ c ∈ C_bad, ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ) ≤
      (p : ℝ) ^ (-κ * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 := by
    calc ∑ c ∈ C_bad, ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ)
        ≤ ∑ c ∈ C_bad, ν_C c * ((A.card : ℝ) * (B.card : ℝ) ^ 2) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (htriv c) (hν_nn c)
      _ = (∑ c ∈ C_bad, ν_C c) * ((A.card : ℝ) * (B.card : ℝ) ^ 2) := by rw [← Finset.sum_mul]
      _ ≤ (p : ℝ) ^ (-κ * (m : ℝ)) * ((A.card : ℝ) * (B.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right htail (by positivity)
      _ = (p : ℝ) ^ (-κ * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 := by ring
  have hpart_good : ∑ c ∈ C_good, ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ) ≤
      (p : ℝ) ^ (-η * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 := by
    have hsum_le1 : ∑ c ∈ C_good, ν_C c ≤ 1 := by
      rw [← hν_sum]
      exact Finset.sum_le_univ_sum_of_nonneg hν_nn
    calc ∑ c ∈ C_good, ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ)
        ≤ ∑ c ∈ C_good, ν_C c * ((p : ℝ) ^ (-η * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2) :=
          Finset.sum_le_sum fun c hc =>
            mul_le_mul_of_nonneg_left (not_lt.mp (Finset.mem_filter.mp hc).2) (hν_nn c)
      _ = (∑ c ∈ C_good, ν_C c) * ((p : ℝ) ^ (-η * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2) := by
          rw [← Finset.sum_mul]
      _ ≤ 1 * ((p : ℝ) ^ (-η * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_le1 (by positivity)
      _ = (p : ℝ) ^ (-η * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 := one_mul _
  have hmin1 : (p : ℝ) ^ (-κ * (m : ℝ)) ≤ (p : ℝ) ^ (-(min η κ) * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1)
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right η κ)) (le_of_lt hm_pos))
  have hmin2 : (p : ℝ) ^ (-η * (m : ℝ)) ≤ (p : ℝ) ^ (-(min η κ) * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1)
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left η κ)) (le_of_lt hm_pos))
  have hAB_nn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) ^ 2 := by positivity
  rw [hsplit]
  calc (∑ c ∈ C_bad, ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ)) +
        (∑ c ∈ C_good, ν_C c * (additiveEnergy A (B.image (c * ·)) : ℝ))
      ≤ (p : ℝ) ^ (-κ * (m : ℝ)) * ((A.card : ℝ) * (B.card : ℝ) ^ 2) +
        (p : ℝ) ^ (-η * (m : ℝ)) * ((A.card : ℝ) * (B.card : ℝ) ^ 2) := by
        linarith only [hpart_bad, hpart_good]
    _ ≤ (p : ℝ) ^ (-(min η κ) * (m : ℝ)) * ((A.card : ℝ) * (B.card : ℝ) ^ 2) +
        (p : ℝ) ^ (-(min η κ) * (m : ℝ)) * ((A.card : ℝ) * (B.card : ℝ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hmin1 hAB_nn)
          (mul_le_mul_of_nonneg_right hmin2 hAB_nn)
    _ = 2 * (p : ℝ) ^ (-(min η κ) * (m : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 := by ring

end UnconditionalEnergySets

/-!
# Part 3: Full Probability-Measure Theorem 1.1 (`unconditional_single_scale_L2_flattening`)
-/

section UnconditionalL2Flattening

/-- Pushforward of a real-valued measure `ν` on `TruncRing (ZMod p) m` under left multiplication
by `u`. -/
def mulPush {p m : ℕ} [NeZero p] (u : TruncRing (ZMod p) m)
    (ν : TruncRing (ZMod p) m → ℝ) (y : TruncRing (ZMod p) m) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => u * x = y), ν x

/-- Additive convolution of two real-valued measures on `TruncRing (ZMod p) m`. -/
def convProb {p m : ℕ} [NeZero p] (ν₁ ν₂ : TruncRing (ZMod p) m → ℝ)
    (z : TruncRing (ZMod p) m) : ℝ :=
  ∑ x : TruncRing (ZMod p) m, ν₁ x * ν₂ (z - x)

/-- Squared `ℓ^2` norm `∑_z μ(z)^2` on `TruncRing (ZMod p) m`. -/
def l2SqProb {p m : ℕ} [NeZero p] (μ : TruncRing (ZMod p) m → ℝ) : ℝ :=
  ∑ z : TruncRing (ZMod p) m, (μ z) ^ 2

private lemma mulPush_nonneg {p m : ℕ} [NeZero p] (u : TruncRing (ZMod p) m)
    {ν : TruncRing (ZMod p) m → ℝ} (hν : ∀ x, 0 ≤ ν x) (y : TruncRing (ZMod p) m) :
    0 ≤ mulPush u ν y :=
  Finset.sum_nonneg fun x _ => hν x

private lemma mulPush_sum {p m : ℕ} [NeZero p] (u : TruncRing (ZMod p) m)
    (ν : TruncRing (ZMod p) m → ℝ) :
    ∑ y : TruncRing (ZMod p) m, mulPush u ν y = ∑ x : TruncRing (ZMod p) m, ν x := by
  unfold mulPush
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq]
  simp

private noncomputable def unitInv {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) : R :=
  ((hu.unit⁻¹ : Rˣ) : R)

private lemma unitInv_mul {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) :
    unitInv hu * u = 1 := by
  dsimp only [unitInv]
  rcases hu with ⟨v, rfl⟩
  have hv : IsUnit.unit (⟨v, rfl⟩ : IsUnit (v : R)) = v := Units.ext (IsUnit.unit_spec _)
  rw [hv]
  exact Units.inv_mul v

private lemma mul_unitInv {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) :
    u * unitInv hu = 1 := by
  rw [mul_comm]; exact unitInv_mul hu

private lemma mulPush_of_isUnit {p m : ℕ} [NeZero p] {u : TruncRing (ZMod p) m}
    (hu : IsUnit u) (ν : TruncRing (ZMod p) m → ℝ) (y : TruncRing (ZMod p) m) :
    mulPush u ν y = ν (unitInv hu * y) := by
  unfold mulPush
  set x₀ : TruncRing (ZMod p) m := unitInv hu * y
  have hfilt : Finset.univ.filter (fun x : TruncRing (ZMod p) m => u * x = y) = {x₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      calc x = 1 * x := (one_mul x).symm
        _ = (unitInv hu * u) * x := by rw [unitInv_mul hu]
        _ = unitInv hu * (u * x) := by rw [mul_assoc]
        _ = x₀ := by rw [h]
    · rintro rfl
      calc u * x₀ = (u * unitInv hu) * y := by dsimp only [x₀]; rw [mul_assoc]
        _ = 1 * y := by rw [mul_unitInv hu]
        _ = y := one_mul y
  rw [hfilt, Finset.sum_singleton]

private lemma l2SqProb_mulPush_of_isUnit {p m : ℕ} [NeZero p] {u : TruncRing (ZMod p) m}
    (hu : IsUnit u) (ν : TruncRing (ZMod p) m → ℝ) :
    l2SqProb (mulPush u ν) = l2SqProb ν := by
  unfold l2SqProb
  simp_rw [mulPush_of_isUnit hu]
  let e : TruncRing (ZMod p) m ≃ TruncRing (ZMod p) m :=
    { toFun := fun y => unitInv hu * y
      invFun := fun x => u * x
      left_inv := fun y => by dsimp only; rw [← mul_assoc, mul_unitInv hu, one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, unitInv_mul hu, one_mul] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma convProb_comm {p m : ℕ} [NeZero p] (f g : TruncRing (ZMod p) m → ℝ)
    (z : TruncRing (ZMod p) m) :
    convProb f g z = convProb g f z := by
  unfold convProb
  refine Fintype.sum_equiv (Equiv.subLeft z) _ _ ?_
  intro x
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

private lemma l2SqProb_convProb_le_right {p m : ℕ} [NeZero p]
    {f g : TruncRing (ZMod p) m → ℝ} (hf : ∀ x, 0 ≤ f x) :
    l2SqProb (convProb f g) ≤ (∑ x : TruncRing (ZMod p) m, f x) ^ 2 * l2SqProb g := by
  have hpt : ∀ z : TruncRing (ZMod p) m,
      (convProb f g z) ^ 2 ≤
        (∑ x : TruncRing (ZMod p) m, f x) * ∑ x : TruncRing (ZMod p) m, f x * (g (z - x)) ^ 2 := by
    intro z
    have heq : convProb f g z =
        ∑ x : TruncRing (ZMod p) m, Real.sqrt (f x) * (Real.sqrt (f x) * g (z - x)) := by
      unfold convProb
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_assoc, Real.mul_self_sqrt (hf x)]
    rw [heq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : TruncRing (ZMod p) m => Real.sqrt (f x))
      (fun x : TruncRing (ZMod p) m => Real.sqrt (f x) * g (z - x))
    have h1 : ∑ x : TruncRing (ZMod p) m, (Real.sqrt (f x)) ^ 2 =
        ∑ x : TruncRing (ZMod p) m, f x :=
      Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hf x)
    have h2 : ∑ x : TruncRing (ZMod p) m, (Real.sqrt (f x) * g (z - x)) ^ 2 =
        ∑ x : TruncRing (ZMod p) m, f x * (g (z - x)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_pow, Real.sq_sqrt (hf x)]
    rwa [h1, h2] at hcs
  calc l2SqProb (convProb f g)
      ≤ ∑ z : TruncRing (ZMod p) m,
          (∑ x : TruncRing (ZMod p) m, f x) * ∑ x : TruncRing (ZMod p) m, f x * (g (z - x)) ^ 2 :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = (∑ x : TruncRing (ZMod p) m, f x) *
          ∑ z : TruncRing (ZMod p) m, ∑ x : TruncRing (ZMod p) m, f x * (g (z - x)) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (∑ x : TruncRing (ZMod p) m, f x) *
          ∑ x : TruncRing (ZMod p) m, f x * ∑ z : TruncRing (ZMod p) m, (g (z - x)) ^ 2 := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
    _ = (∑ x : TruncRing (ZMod p) m, f x) *
          ∑ x : TruncRing (ZMod p) m, f x * l2SqProb g := by
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
    _ = (∑ x : TruncRing (ZMod p) m, f x) ^ 2 * l2SqProb g := by
        rw [← Finset.sum_mul, ← mul_assoc, sq]

private lemma l2SqProb_convProb_le_left {p m : ℕ} [NeZero p]
    {f g : TruncRing (ZMod p) m → ℝ} (hg : ∀ y, 0 ≤ g y) :
    l2SqProb (convProb f g) ≤ l2SqProb f * (∑ y : TruncRing (ZMod p) m, g y) ^ 2 := by
  have hcomm : convProb f g = convProb g f := funext (convProb_comm f g)
  rw [hcomm, mul_comm]
  exact l2SqProb_convProb_le_right hg

private lemma l2SqProb_sum_le {p m : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (h : ι → TruncRing (ZMod p) m → ℝ) :
    l2SqProb (fun z => ∑ i ∈ s, h i z) ≤ (s.card : ℝ) * ∑ i ∈ s, l2SqProb (h i) := by
  have hpt : ∀ z : TruncRing (ZMod p) m,
      (∑ i ∈ s, h i z) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (h i z) ^ 2 := by
    intro z
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => h i z)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs
  calc l2SqProb (fun z => ∑ i ∈ s, h i z)
      ≤ ∑ z : TruncRing (ZMod p) m, (s.card : ℝ) * ∑ i ∈ s, (h i z) ^ 2 :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = (s.card : ℝ) * ∑ z : TruncRing (ZMod p) m, ∑ i ∈ s, (h i z) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (s.card : ℝ) * ∑ i ∈ s, l2SqProb (h i) := by
        congr 1; exact Finset.sum_comm

private lemma l2SqProb_convProb_bucket_le_energy {p m : ℕ} [NeZero p]
    (A B : Finset (TruncRing (ZMod p) m)) {u : TruncRing (ZMod p) m} (hu : IsUnit u)
    {c_A c_B : ℝ} (hcA : 0 ≤ c_A) (_hcB : 0 ≤ c_B)
    {f g : TruncRing (ZMod p) m → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf_ub : ∀ x, f x ≤ if x ∈ A then c_A else 0)
    (hg0 : ∀ y, 0 ≤ g y) (hg_ub : ∀ y, g y ≤ if y ∈ B then c_B else 0) :
    l2SqProb (convProb f (mulPush u g)) ≤
      c_A ^ 2 * c_B ^ 2 * (additiveEnergy A (B.image (u * ·)) : ℝ) := by
  let S : Finset (TruncRing (ZMod p) m) := B.image (u * ·)
  have hg_push : ∀ y : TruncRing (ZMod p) m, mulPush u g y ≤ if y ∈ S then c_B else 0 := by
    intro y
    rw [mulPush_of_isUnit hu]
    have hmem : unitInv hu * y ∈ B ↔ y ∈ S := by
      simp only [S, Finset.mem_image]
      constructor
      · intro h
        exact ⟨unitInv hu * y, h, by rw [← mul_assoc, mul_unitInv hu, one_mul]⟩
      · rintro ⟨b, hb, rfl⟩
        rw [← mul_assoc, unitInv_mul hu, one_mul]
        exact hb
    have h1 := hg_ub (unitInv hu * y)
    by_cases hy : y ∈ S
    · have hy' : unitInv hu * y ∈ B := hmem.mpr hy
      simpa only [hy, hy', ↓reduceIte] using h1
    · have hy' : unitInv hu * y ∉ B := fun h => hy (hmem.mp h)
      simpa only [hy, hy', ↓reduceIte] using h1
  have hpt : ∀ z : TruncRing (ZMod p) m,
      convProb f (mulPush u g) z ≤ c_A * c_B * (sumRep A S z : ℝ) := by
    intro z
    have hrep_eq : sumRep A S z = (A.filter (fun x => z - x ∈ S)).card := by
      unfold sumRep
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
        refine ⟨hq.1.1, ?_⟩
        have : z - q.1 = q.2 := by rw [← hq.2]; abel
        rw [this]; exact hq.1.2
      · intro q₁ hq₁ q₂ hq₂ h
        simp only [Finset.mem_filter] at hq₁ hq₂
        have h2 : q₁.2 = q₂.2 := by
          have := hq₁.2.trans hq₂.2.symm
          rw [h] at this; exact add_left_cancel this
        exact Prod.ext h h2
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
        exact ⟨(x, z - x), ⟨⟨hx.1, hx.2⟩, add_sub_cancel x z⟩, rfl⟩
    unfold convProb
    calc ∑ x : TruncRing (ZMod p) m, f x * mulPush u g (z - x)
        ≤ ∑ x : TruncRing (ZMod p) m,
            (if x ∈ A then c_A else 0) * (if z - x ∈ S then c_B else 0) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul (hf_ub x) (hg_push (z - x)) (mulPush_nonneg u hg0 _) (by split_ifs <;> linarith)
      _ = ∑ x ∈ A, c_A * (if z - x ∈ S then c_B else 0) := by
          have h1 : ∀ x : TruncRing (ZMod p) m,
              (if x ∈ A then c_A else 0) * (if z - x ∈ S then c_B else 0) =
                if x ∈ A then c_A * (if z - x ∈ S then c_B else 0) else 0 := fun x => by
            split_ifs <;> ring
          simp_rw [h1, ← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun x : TruncRing (ZMod p) m => x ∈ A) = A := by
            ext x; simp
          rw [hfilt]
      _ = c_A * ∑ x ∈ A, (if z - x ∈ S then c_B else 0) := by rw [← Finset.mul_sum]
      _ = c_A * (c_B * ((A.filter (fun x => z - x ∈ S)).card : ℝ)) := by
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = c_A * c_B * (sumRep A S z : ℝ) := by rw [hrep_eq]; ring
  have hconv_nn : ∀ z : TruncRing (ZMod p) m, 0 ≤ convProb f (mulPush u g) z := fun z =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hf0 x) (mulPush_nonneg u hg0 _)
  calc l2SqProb (convProb f (mulPush u g))
      ≤ ∑ z : TruncRing (ZMod p) m, (c_A * c_B * (sumRep A S z : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (hconv_nn z) (hpt z) 2
    _ = c_A ^ 2 * c_B ^ 2 * ∑ z : TruncRing (ZMod p) m, (sumRep A S z : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _; ring
    _ = c_A ^ 2 * c_B ^ 2 * ∑ z ∈ A + S, (sumRep A S z : ℝ) ^ 2 := by
        congr 1
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro z _ hz
        simp [sumRep_eq_zero_of_not_mem_add hz]
    _ = c_A ^ 2 * c_B ^ 2 * (additiveEnergy A S : ℝ) := by
        unfold additiveEnergy; push_cast; rfl

private noncomputable def dyadicPart {p m : ℕ} (L : ℕ) (ν : TruncRing (ZMod p) m → ℝ) :
    Option (Fin L) → TruncRing (ZMod p) m → ℝ
  | none, x => if ν x ≤ (2 : ℝ) ^ (-(L : ℤ)) then ν x else 0
  | some i, x =>
      if (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) < ν x ∧ ν x ≤ (2 : ℝ) ^ (-(i.1 : ℤ)) then ν x else 0

private lemma dyadicPart_nonneg {p m : ℕ} {L : ℕ} {ν : TruncRing (ZMod p) m → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (o : Option (Fin L)) (x : TruncRing (ZMod p) m) :
    0 ≤ dyadicPart L ν o x := by
  cases o with
  | none => dsimp only [dyadicPart]; split_ifs <;> [exact hν x; exact le_rfl]
  | some i => dsimp only [dyadicPart]; split_ifs <;> [exact hν x; exact le_rfl]

private lemma dyadicPart_le {p m : ℕ} {L : ℕ} {ν : TruncRing (ZMod p) m → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (o : Option (Fin L)) (x : TruncRing (ZMod p) m) :
    dyadicPart L ν o x ≤ ν x := by
  cases o with
  | none => dsimp only [dyadicPart]; split_ifs <;> [exact le_rfl; exact hν x]
  | some i => dsimp only [dyadicPart]; split_ifs <;> [exact le_rfl; exact hν x]

private lemma sum_dyadicPart_eq {p m : ℕ} {L : ℕ} (hL : 1 ≤ L)
    {ν : TruncRing (ZMod p) m → ℝ} (hν_le1 : ∀ x, ν x ≤ 1) (x : TruncRing (ZMod p) m) :
    ∑ o : Option (Fin L), dyadicPart L ν o x = ν x := by
  by_cases htail : ν x ≤ (2 : ℝ) ^ (-(L : ℤ))
  · rw [Finset.sum_eq_single (none : Option (Fin L))]
    · change (if ν x ≤ (2 : ℝ) ^ (-(L : ℤ)) then ν x else 0) = ν x
      split_ifs
      rfl
    · intro o _ ho
      cases o with
      | none => exact (ho rfl).elim
      | some i =>
        change (if (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) < ν x ∧ ν x ≤ (2 : ℝ) ^ (-(i.1 : ℤ))
          then ν x else 0) = 0
        have hle : (2 : ℝ) ^ (-(L : ℤ)) ≤ (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        split_ifs with h
        · exact (not_lt.mpr (le_trans htail hle) h.1).elim
        · rfl
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · push Not at htail
    let S : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => ν x ≤ (2 : ℝ) ^ (-(i.1 : ℤ)))
    have hSne : S.Nonempty := by
      refine ⟨⟨0, hL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using hν_le1 x
    set i₀ : Fin L := S.max' hSne
    have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hSne
    have hi₀_ub : ν x ≤ (2 : ℝ) ^ (-(i₀.1 : ℤ)) := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_lb : (2 : ℝ) ^ (-((i₀.1 + 1 : ℕ) : ℤ)) < ν x := by
      by_cases hlast : i₀.1 + 1 < L
      · by_contra hle
        push Not at hle
        have hmem : (⟨i₀.1 + 1, hlast⟩ : Fin L) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hmax := Finset.le_max' S ⟨i₀.1 + 1, hlast⟩ hmem
        change i₀.1 + 1 ≤ i₀.1 at hmax
        omega
      · have heq : i₀.1 + 1 = L := by omega
        rwa [heq]
    rw [Finset.sum_eq_single (some i₀)]
    · change (if (2 : ℝ) ^ (-((i₀.1 + 1 : ℕ) : ℤ)) < ν x ∧ ν x ≤ (2 : ℝ) ^ (-(i₀.1 : ℤ))
        then ν x else 0) = ν x
      split_ifs with h
      · rfl
      · exact (h ⟨hi₀_lb, hi₀_ub⟩).elim
    · intro o _ ho
      cases o with
      | none =>
        change (if ν x ≤ (2 : ℝ) ^ (-(L : ℤ)) then ν x else 0) = 0
        split_ifs with h
        · exact (not_le.mpr htail h).elim
        · rfl
      | some i =>
        change (if (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) < ν x ∧ ν x ≤ (2 : ℝ) ^ (-(i.1 : ℤ))
          then ν x else 0) = 0
        have hne : i.1 ≠ i₀.1 := fun h => ho (congrArg some (Fin.ext h))
        by_cases hlt : i.1 < i₀.1
        · have hle : (2 : ℝ) ^ (-(i₀.1 : ℤ)) ≤ (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          split_ifs with h
          · exact (not_lt.mpr (le_trans hi₀_ub hle) h.1).elim
          · rfl
        · have hgt : i₀.1 < i.1 := by omega
          split_ifs with h
          · exfalso
            have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
            have hmax := Finset.le_max' S i hmem
            change i.1 ≤ i₀.1 at hmax
            omega
          · rfl
    · intro habs; exact (habs (Finset.mem_univ _)).elim

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤
        (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      linarith only [h, hnn]
    linarith only [hunion, ih]

/-- **Theorem 1.1 (Unconditional Single-Scale `L^2`-Flattening for Probability Measures)**:
Full probability-measure upgrade of `unconditional_single_scale_energy_sets` on
`TruncRing (ZMod p) m` via dyadic mass-layer decomposition. -/
theorem unconditional_single_scale_L2_flattening
    {p : ℕ} [Fact p.Prime] {α₀ β γ : ℝ}
    (hα₀_pos : 0 < α₀) (hβ_pos : 0 < β) (hγ_pos : 0 < γ)
    (hα₀_lt : α₀ < min 1 (alphaKneser β γ)) :
    ∃ (η κ ζ : ℝ) (m₀ : ℕ),
      0 < η ∧ 0 < κ ∧ 0 < ζ ∧ ζ ≤ min η (κ / 2) / 2 ∧ 1 ≤ m₀ ∧
      ∀ (m : ℕ), m₀ ≤ m → ∀ (α : ℝ), 0 < α → α ≤ α₀ →
      ∀ (ν_A ν_B ν_C : TruncRing (ZMod p) m → ℝ),
      (∀ x, 0 ≤ ν_A x) → (∑ x : TruncRing (ZMod p) m, ν_A x = 1) →
      (∀ x, 0 ≤ ν_B x) → (∑ x : TruncRing (ZMod p) m, ν_B x = 1) →
      (∀ c, 0 ≤ ν_C c) → (∑ c : TruncRing (ZMod p) m, ν_C c = 1) →
      (∀ c, ¬IsUnit c → ν_C c = 0) →
      (l2SqProb ν_A ≤ (p : ℝ) ^ ((ζ - α) * (m : ℝ))) →
      (∀ (r : ℕ) (hr : r ≤ m) (x : TruncRing (ZMod p) m),
        ∑ y ∈ TruncRing.ballTR r hr x, ν_B y ≤ (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ))) →
      (∀ (r : ℕ) (hr : r ≤ m) (x : TruncRing (ZMod p) m),
        ∑ c ∈ TruncRing.ballTR r hr x, ν_C c ≤ (p : ℝ) ^ (ζ * (m : ℝ) - γ * (r : ℝ))) →
      (∑ u ∈ Finset.univ.filter (fun u =>
          (p : ℝ) ^ (-(α + η) * (m : ℝ)) < l2SqProb (convProb ν_A (mulPush u ν_B))), ν_C u ≤
        (p : ℝ) ^ (-κ * (m : ℝ))) ∧
      (∑ u : TruncRing (ZMod p) m, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B)) ≤
        2 * (p : ℝ) ^ (-(α + min η (κ / 2) / 2) * (m : ℝ))) := by
  have hp_prime : p.Prime := Fact.out
  have hp_two : 2 ≤ p := hp_prime.two_le
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_two
  have hα₀_lt1 : α₀ < 1 := lt_of_lt_of_le hα₀_lt (min_le_left _ _)
  obtain ⟨η₁, κ₁, ζ₁, m₁, hη₁_pos, hκ₁_pos, hζ₁_pos, _hζ₁_le, hm₁_ge1, hsets⟩ :=
    unconditional_single_scale_energy_sets (p := p) hα₀_pos hβ_pos hγ_pos hα₀_lt
  set η : ℝ := min (min (ζ₁ / 4) (η₁ / 4)) (1 / 4)
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hη_le_ζ₁ : η ≤ ζ₁ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_le_η₁ : η ≤ η₁ / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη_le_q : η ≤ 1 / 4 := min_le_right _ _
  set κ : ℝ := κ₁ / 2
  have hκ_pos : 0 < κ := by positivity
  set ζ : ℝ := min (min η (κ / 2) / 2) (min (ζ₁ / 4) (η₁ / 4))
  have hζ_pos : 0 < ζ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hζ_le_min : ζ ≤ min η (κ / 2) / 2 := min_le_left _ _
  have hζ_le_ζ₁ : ζ ≤ ζ₁ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hζ_le_η₁ : ζ ≤ η₁ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set C_L : ℝ := 3 * Real.log (p : ℝ) / Real.log 2 + 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCL_pos : 0 < C_L := by
    have : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    dsimp only [C_L]; positivity
  obtain ⟨m_poly4, _hm_p4_1, hm_poly4⟩ :=
    exists_m0_poly_le_rpow (p := p) 4 (A := 16 * C_L ^ 4) (c := η) (by positivity) hη_pos
  obtain ⟨m_poly2, _hm_p2_1, hm_poly2⟩ :=
    exists_m0_poly_le_rpow (p := p) 2 (A := C_L ^ 2) (c := κ₁ / 2) (by positivity) (by positivity)
  set m_two : ℕ := Nat.ceil (4 / ζ₁) + 1
  set m₀ : ℕ := max m₁ (max m_poly4 (max m_poly2 m_two))
  have hm₀_ge1 : 1 ≤ m₀ := le_trans hm₁_ge1 (le_max_left _ _)
  refine ⟨η, κ, ζ, m₀, hη_pos, hκ_pos, hζ_pos, hζ_le_min, hm₀_ge1, ?_⟩
  intro m hm α hα_pos hα_le ν_A ν_B ν_C hνA_nn hνA_sum hνB_nn hνB_sum hνC_nn hνC_sum hνC_unit
    hνA_l2 hνB_frost hνC_frost
  have hm_ge_m₁ : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans hm₁_ge1 hm_ge_m₁
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hνA_le1 : ∀ x, ν_A x ≤ 1 := fun x => by
    rw [← hνA_sum]
    exact Finset.single_le_sum (fun y _ => hνA_nn y) (Finset.mem_univ x)
  have hνB_le1 : ∀ x, ν_B x ≤ 1 := fun x => by
    rw [← hνB_sum]
    exact Finset.single_le_sum (fun y _ => hνB_nn y) (Finset.mem_univ x)
  -- Dyadic depth L
  set L : ℕ := Nat.ceil (3 * (m : ℝ) * Real.log (p : ℝ) / Real.log 2) + 1
  have hL_ge1 : 1 ≤ L := Nat.succ_pos _
  have hL_le_CL : ((L : ℝ) + 1) ≤ C_L * ((m : ℝ) + 1) := by
    have hceil_lt : (Nat.ceil (3 * (m : ℝ) * Real.log (p : ℝ) / Real.log 2) : ℝ) <
        3 * (m : ℝ) * Real.log (p : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by
        have : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
        positivity)
    have hL_cast : (L : ℝ) = (Nat.ceil (3 * (m : ℝ) * Real.log (p : ℝ) / Real.log 2) : ℝ) + 1 := by
      dsimp only [L]; push_cast; ring
    have hlog_nn : 0 ≤ 3 * Real.log (p : ℝ) / Real.log 2 := by
      have : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1; positivity
    have heq : 3 * (m : ℝ) * Real.log (p : ℝ) / Real.log 2 =
        (3 * Real.log (p : ℝ) / Real.log 2) * (m : ℝ) := by ring
    dsimp only [C_L]
    nlinarith only [hceil_lt, hL_cast, heq, hlog_nn, hm_pos]
  have h2L_ge_p3m : (p : ℝ) ^ (3 * (m : ℝ)) ≤ (2 : ℝ) ^ L := by
    have h1 : 3 * (m : ℝ) * Real.log (p : ℝ) / Real.log 2 ≤ (L : ℝ) := by
      have hceil : 3 * (m : ℝ) * Real.log (p : ℝ) / Real.log 2 ≤
          (Nat.ceil (3 * (m : ℝ) * Real.log (p : ℝ) / Real.log 2) : ℝ) := Nat.le_ceil _
      have hL_cast : (L : ℝ) = (Nat.ceil (3 * (m : ℝ) * Real.log (p : ℝ) / Real.log 2) : ℝ) + 1 := by
        dsimp only [L]; push_cast; ring
      linarith only [hceil, hL_cast]
    have h2 : 3 * (m : ℝ) * Real.log (p : ℝ) ≤ (L : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp h1
    rw [Real.rpow_def_of_pos hp_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (by linarith only [h2])
  have h2negL_le : (2 : ℝ) ^ (-(L : ℤ)) ≤ (p : ℝ) ^ (-3 * (m : ℝ)) := by
    rw [zpow_neg, zpow_natCast, show (-3 * (m : ℝ)) = -(3 * (m : ℝ)) by ring,
      Real.rpow_neg (le_of_lt hp_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos _) h2L_ge_p3m
  -- Define buckets A_i, B_j and good pairs
  let A_buck : Fin L → Finset (TruncRing (ZMod p) m) := fun i =>
    Finset.univ.filter (fun x =>
      (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) < ν_A x ∧ ν_A x ≤ (2 : ℝ) ^ (-(i.1 : ℤ)))
  let B_buck : Fin L → Finset (TruncRing (ZMod p) m) := fun j =>
    Finset.univ.filter (fun y =>
      (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℤ)) < ν_B y ∧ ν_B y ≤ (2 : ℝ) ^ (-(j.1 : ℤ)))
  let w_B : Fin L → ℝ := fun j => ∑ y ∈ B_buck j, ν_B y
  let isGoodPair : Fin L × Fin L → Prop := fun ij =>
    (A_buck ij.1).Nonempty ∧ (B_buck ij.2).Nonempty ∧
    ((A_buck ij.1).card : ℝ) ≤ (p : ℝ) ^ ((α + ζ₁) * (m : ℝ)) ∧
    (p : ℝ) ^ (-(ζ₁ / 2) * (m : ℝ)) ≤ w_B ij.2
  let BadPair : Fin L × Fin L → Finset (TruncRing (ZMod p) m) := fun ij =>
    if isGoodPair ij then
      Finset.univ.filter (fun u =>
        (p : ℝ) ^ (-η₁ * (m : ℝ)) * ((A_buck ij.1).card : ℝ) * ((B_buck ij.2).card : ℝ) ^ 2 <
          (additiveEnergy (A_buck ij.1) ((B_buck ij.2).image (u * ·)) : ℝ))
    else ∅
  let BadUnion : Finset (TruncRing (ZMod p) m) :=
    (Finset.univ : Finset (Fin L × Fin L)).biUnion BadPair
  -- Bound ν_C(BadPair ij) ≤ p^(-κ₁ m) for every pair ij
  have hBadPair_wt : ∀ ij : Fin L × Fin L,
      ∑ u ∈ BadPair ij, ν_C u ≤ (p : ℝ) ^ (-κ₁ * (m : ℝ)) := by
    intro ij
    by_cases hgood : isGoodPair ij
    · have ⟨hAne, hBne, hA_ub, hwB_lb⟩ := hgood
      have hB_frost : ∀ (r : ℕ) (hr : r ≤ m) (x : TruncRing (ZMod p) m),
          (((B_buck ij.2 ∩ TruncRing.ballTR r hr x).card : ℝ) ≤
            (p : ℝ) ^ (ζ₁ * (m : ℝ) - β * (r : ℝ)) * ((B_buck ij.2).card : ℝ)) := by
        intro r hr x
        have hball_lb : (((B_buck ij.2 ∩ TruncRing.ballTR r hr x).card : ℝ)) *
            (2 : ℝ) ^ (-((ij.2.1 + 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ)) := by
          calc (((B_buck ij.2 ∩ TruncRing.ballTR r hr x).card : ℝ)) *
                (2 : ℝ) ^ (-((ij.2.1 + 1 : ℕ) : ℤ))
              = ∑ _y ∈ B_buck ij.2 ∩ TruncRing.ballTR r hr x, (2 : ℝ) ^ (-((ij.2.1 + 1 : ℕ) : ℤ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ y ∈ B_buck ij.2 ∩ TruncRing.ballTR r hr x, ν_B y :=
                Finset.sum_le_sum fun y hy =>
                  le_of_lt (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2.1
            _ ≤ ∑ y ∈ TruncRing.ballTR r hr x, ν_B y :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun y _ _ => hνB_nn y)
            _ ≤ (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ)) := hνB_frost r hr x
        have hwB_ub : w_B ij.2 ≤ ((B_buck ij.2).card : ℝ) * (2 : ℝ) ^ (-(ij.2.1 : ℤ)) := by
          calc w_B ij.2
              ≤ ∑ _y ∈ B_buck ij.2, (2 : ℝ) ^ (-(ij.2.1 : ℤ)) :=
                Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2.2
            _ = ((B_buck ij.2).card : ℝ) * (2 : ℝ) ^ (-(ij.2.1 : ℤ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have h2step : (2 : ℝ) ^ (-(ij.2.1 : ℤ)) = 2 * (2 : ℝ) ^ (-((ij.2.1 + 1 : ℕ) : ℤ)) := by
          have : -(ij.2.1 : ℤ) = -((ij.2.1 + 1 : ℕ) : ℤ) + 1 := by omega
          rw [this, zpow_add_one₀ (by norm_num)]; ring
        have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((ij.2.1 + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
        have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ((ζ₁ / 4) * (m : ℝ)) := by
          have hm_t : m_two ≤ m :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
          have h1 : 4 / ζ₁ ≤ (m : ℝ) := by
            have hc : 4 / ζ₁ ≤ (Nat.ceil (4 / ζ₁) : ℝ) := Nat.le_ceil _
            have h2 : Nat.ceil (4 / ζ₁) ≤ m := le_trans (Nat.le_succ _) hm_t
            exact le_trans hc (by exact_mod_cast h2)
          have h2 : (1 : ℝ) ≤ (ζ₁ / 4) * (m : ℝ) := by
            have := (div_le_iff₀ hζ₁_pos).mp h1
            linarith only [this]
          calc (2 : ℝ) ≤ (p : ℝ) := hp_ge2
            _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ ((ζ₁ / 4) * (m : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) h2
        have hmul : (((B_buck ij.2 ∩ TruncRing.ballTR r hr x).card : ℝ)) * w_B ij.2 ≤
            (2 * (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ))) * ((B_buck ij.2).card : ℝ) := by
          have h1 : w_B ij.2 ≤ 2 * ((B_buck ij.2).card : ℝ) * (2 : ℝ) ^ (-((ij.2.1 + 1 : ℕ) : ℤ)) := by
            rw [h2step] at hwB_ub; linarith only [hwB_ub]
          have hnn : 0 ≤ (((B_buck ij.2 ∩ TruncRing.ballTR r hr x).card : ℝ)) := Nat.cast_nonneg _
          have h2 := mul_le_mul_of_nonneg_left h1 hnn
          have h3 := mul_le_mul_of_nonneg_left hball_lb (by positivity : (0 : ℝ) ≤ 2 * ((B_buck ij.2).card : ℝ))
          linarith only [h2, h3]
        have h1 : (((B_buck ij.2 ∩ TruncRing.ballTR r hr x).card : ℝ)) *
            (p : ℝ) ^ (-(ζ₁ / 2) * (m : ℝ)) ≤
            ((p : ℝ) ^ ((ζ₁ / 4) * (m : ℝ)) * (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ))) *
              ((B_buck ij.2).card : ℝ) := by
          have hL := mul_le_mul_of_nonneg_left hwB_lb
            (Nat.cast_nonneg (B_buck ij.2 ∩ TruncRing.ballTR r hr x).card)
          have hR := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2le
              (le_of_lt (Real.rpow_pos_of_pos hp_pos (ζ * (m : ℝ) - β * (r : ℝ)))))
            (Nat.cast_nonneg (B_buck ij.2).card)
          exact le_trans hL (le_trans hmul hR)
        have hmul_pos := mul_le_mul_of_nonneg_right h1
          (le_of_lt (Real.rpow_pos_of_pos hp_pos ((ζ₁ / 2) * (m : ℝ))))
        have hL_simp : (((B_buck ij.2 ∩ TruncRing.ballTR r hr x).card : ℝ)) *
            (p : ℝ) ^ (-(ζ₁ / 2) * (m : ℝ)) * (p : ℝ) ^ ((ζ₁ / 2) * (m : ℝ)) =
            (((B_buck ij.2 ∩ TruncRing.ballTR r hr x).card : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hp_pos]
          simp only [neg_mul, neg_add_cancel, Real.rpow_zero, mul_one]
        have hR_simp : (p : ℝ) ^ ((ζ₁ / 4) * (m : ℝ)) * (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ)) *
            ((B_buck ij.2).card : ℝ) * (p : ℝ) ^ ((ζ₁ / 2) * (m : ℝ)) =
            (p : ℝ) ^ ((3 * ζ₁ / 4 + ζ) * (m : ℝ) - β * (r : ℝ)) * ((B_buck ij.2).card : ℝ) := by
          have hcomb : (p : ℝ) ^ ((ζ₁ / 4) * (m : ℝ)) * (p : ℝ) ^ (ζ * (m : ℝ) - β * (r : ℝ)) *
              (p : ℝ) ^ ((ζ₁ / 2) * (m : ℝ)) =
              (p : ℝ) ^ ((3 * ζ₁ / 4 + ζ) * (m : ℝ) - β * (r : ℝ)) := by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
          rw [← hcomb]; ring
        rw [hL_simp, hR_simp] at hmul_pos
        have hexp : (3 * ζ₁ / 4 + ζ) * (m : ℝ) - β * (r : ℝ) ≤ ζ₁ * (m : ℝ) - β * (r : ℝ) := by
          nlinarith only [hζ_le_ζ₁, hm_pos]
        exact le_trans hmul_pos (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp) (Nat.cast_nonneg _))
      have hνC_frost1 : ∀ (r : ℕ) (hr : r ≤ m) (x : TruncRing (ZMod p) m),
          ∑ c ∈ TruncRing.ballTR r hr x, ν_C c ≤ (p : ℝ) ^ (ζ₁ * (m : ℝ) - γ * (r : ℝ)) := by
        intro r hr x
        exact le_trans (hνC_frost r hr x) (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1)
          (by nlinarith only [hζ_le_ζ₁, hζ₁_pos, hm_pos]))
      have hres := (hsets m hm_ge_m₁ α hα_pos hα_le (A_buck ij.1) (B_buck ij.2)
        hAne hBne hA_ub hB_frost ν_C hνC_nn hνC_sum hνC_unit hνC_frost1).1
      simpa only [BadPair, hgood, ↓reduceIte] using hres
    · simp only [BadPair, hgood, ↓reduceIte, Finset.sum_empty]
      exact le_of_lt (Real.rpow_pos_of_pos hp_pos _)
  -- Union bound on ν_C(BadUnion) ≤ p^(-κ m)
  have hBadUnion_wt : ∑ u ∈ BadUnion, ν_C u ≤ (p : ℝ) ^ (-κ * (m : ℝ)) := by
    have hsum_le : ∑ u ∈ BadUnion, ν_C u ≤
        ∑ ij : Fin L × Fin L, ∑ u ∈ BadPair ij, ν_C u :=
      sum_biUnion_le_of_nonneg Finset.univ BadPair ν_C hνC_nn
    have hL2_le : ((L : ℝ) ^ 2) ≤ (p : ℝ) ^ ((κ₁ / 2) * (m : ℝ)) := by
      have hm_p2 : m_poly2 ≤ m :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
      have hL_le : (L : ℝ) ≤ C_L * ((m : ℝ) + 1) := by linarith only [hL_le_CL]
      calc (L : ℝ) ^ 2
          ≤ (C_L * ((m : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 2
        _ = C_L ^ 2 * ((m : ℝ) + 1) ^ 2 := mul_pow C_L _ 2
        _ ≤ (p : ℝ) ^ ((κ₁ / 2) * (m : ℝ)) := hm_poly2 m hm_p2
    calc ∑ u ∈ BadUnion, ν_C u
        ≤ ∑ ij : Fin L × Fin L, ∑ u ∈ BadPair ij, ν_C u := hsum_le
      _ ≤ ∑ _ij : Fin L × Fin L, (p : ℝ) ^ (-κ₁ * (m : ℝ)) :=
          Finset.sum_le_sum fun ij _ => hBadPair_wt ij
      _ = ((L : ℝ) ^ 2) * (p : ℝ) ^ (-κ₁ * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq]
      _ ≤ (p : ℝ) ^ ((κ₁ / 2) * (m : ℝ)) * (p : ℝ) ^ (-κ₁ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hL2_le (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
      _ = (p : ℝ) ^ (-κ * (m : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; congr 1; dsimp only [κ]; ring
  -- Pointwise L2 bound for every unit u ∉ BadUnion
  have hgood_u : ∀ u : TruncRing (ZMod p) m, IsUnit u → u ∉ BadUnion →
      l2SqProb (convProb ν_A (mulPush u ν_B)) ≤ (p : ℝ) ^ (-(α + η) * (m : ℝ)) := by
    intro u hu hu_not
    have hdecomp : convProb ν_A (mulPush u ν_B) =
        fun z => ∑ pair : Option (Fin L) × Option (Fin L),
          convProb (dyadicPart L ν_A pair.1) (mulPush u (dyadicPart L ν_B pair.2)) z := by
      funext z
      unfold convProb
      simp_rw [← sum_dyadicPart_eq hL_ge1 hνA_le1, mulPush_of_isUnit hu,
        ← sum_dyadicPart_eq hL_ge1 hνB_le1]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro oa _
      exact Finset.sum_comm
    have hpair_bd : ∀ pair : Option (Fin L) × Option (Fin L),
        l2SqProb (convProb (dyadicPart L ν_A pair.1) (mulPush u (dyadicPart L ν_B pair.2))) ≤
          16 * (p : ℝ) ^ (-(α + 2 * η) * (m : ℝ)) := by
      rintro ⟨oa, ob⟩
      have hsumA_le1 : ∑ x : TruncRing (ZMod p) m, dyadicPart L ν_A oa x ≤ 1 := by
        rw [← hνA_sum]
        exact Finset.sum_le_sum fun x _ => dyadicPart_le hνA_nn oa x
      have hsumB_le1 : ∑ y : TruncRing (ZMod p) m, mulPush u (dyadicPart L ν_B ob) y ≤ 1 := by
        rw [mulPush_sum, ← hνB_sum]
        exact Finset.sum_le_sum fun y _ => dyadicPart_le hνB_nn ob y
      have htail_bound : ∀ (ν : TruncRing (ZMod p) m → ℝ), (∀ x, 0 ≤ ν x) →
          l2SqProb (dyadicPart L ν none) ≤ (p : ℝ) ^ (-5 * (m : ℝ)) := by
        intro ν hν
        have hpt : ∀ x : TruncRing (ZMod p) m,
            (dyadicPart L ν none x) ^ 2 ≤ ((p : ℝ) ^ (-3 * (m : ℝ))) ^ 2 := by
          intro x
          have hle : dyadicPart L ν none x ≤ (p : ℝ) ^ (-3 * (m : ℝ)) := by
            dsimp only [dyadicPart]
            split_ifs with h
            · exact le_trans h h2negL_le
            · exact le_of_lt (Real.rpow_pos_of_pos hp_pos _)
          exact pow_le_pow_left₀ (dyadicPart_nonneg hν none x) hle 2
        calc l2SqProb (dyadicPart L ν none)
            ≤ ∑ _x : TruncRing (ZMod p) m, ((p : ℝ) ^ (-3 * (m : ℝ))) ^ 2 :=
              Finset.sum_le_sum fun x _ => hpt x
          _ = (p : ℝ) ^ (m : ℝ) * (p : ℝ) ^ (-6 * (m : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, card_truncRing_zmod p m, nsmul_eq_mul,
                Nat.cast_pow, ← Real.rpow_natCast]
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; push_cast; ring
          _ = (p : ℝ) ^ (-5 * (m : ℝ)) := by
              rw [← Real.rpow_add hp_pos]; congr 1; ring
      have hp5_le : (p : ℝ) ^ (-5 * (m : ℝ)) ≤ 16 * (p : ℝ) ^ (-(α + 2 * η) * (m : ℝ)) := by
        have h1 : (p : ℝ) ^ (-5 * (m : ℝ)) ≤ (p : ℝ) ^ (-(α + 2 * η) * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1)
            (by nlinarith only [hα_le, hα₀_lt1, hη_le_q, hm_pos])
        have hnn := le_of_lt (Real.rpow_pos_of_pos hp_pos (-(α + 2 * η) * (m : ℝ)))
        linarith only [h1, hnn]
      cases oa with
      | none =>
        have h1 := l2SqProb_convProb_le_left (f := dyadicPart L ν_A none)
          (g := mulPush u (dyadicPart L ν_B ob)) (mulPush_nonneg u (dyadicPart_nonneg hνB_nn ob))
        have hsq1 : (∑ y : TruncRing (ZMod p) m, mulPush u (dyadicPart L ν_B ob) y) ^ 2 ≤ 1 := by
          have hnn : 0 ≤ ∑ y : TruncRing (ZMod p) m, mulPush u (dyadicPart L ν_B ob) y :=
            Finset.sum_nonneg fun y _ => mulPush_nonneg u (dyadicPart_nonneg hνB_nn ob) y
          nlinarith only [hsumB_le1, hnn]
        have h2 := htail_bound ν_A hνA_nn
        have h3 : l2SqProb (dyadicPart L ν_A none) *
            (∑ y : TruncRing (ZMod p) m, mulPush u (dyadicPart L ν_B ob) y) ^ 2 ≤
            (p : ℝ) ^ (-5 * (m : ℝ)) := by
          calc l2SqProb (dyadicPart L ν_A none) *
                (∑ y : TruncRing (ZMod p) m, mulPush u (dyadicPart L ν_B ob) y) ^ 2
              ≤ (p : ℝ) ^ (-5 * (m : ℝ)) * 1 :=
                mul_le_mul h2 hsq1 (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
            _ = (p : ℝ) ^ (-5 * (m : ℝ)) := mul_one _
        exact le_trans h1 (le_trans h3 hp5_le)
      | some i =>
        cases ob with
        | none =>
          have h1 := l2SqProb_convProb_le_right (f := dyadicPart L ν_A (some i))
            (g := mulPush u (dyadicPart L ν_B none)) (dyadicPart_nonneg hνA_nn (some i))
          rw [l2SqProb_mulPush_of_isUnit hu] at h1
          have hsq1 : (∑ x : TruncRing (ZMod p) m, dyadicPart L ν_A (some i) x) ^ 2 ≤ 1 := by
            have hnn : 0 ≤ ∑ x : TruncRing (ZMod p) m, dyadicPart L ν_A (some i) x :=
              Finset.sum_nonneg fun x _ => dyadicPart_nonneg hνA_nn (some i) x
            nlinarith only [hsumA_le1, hnn]
          have h2 := htail_bound ν_B hνB_nn
          have h3 : (∑ x : TruncRing (ZMod p) m, dyadicPart L ν_A (some i) x) ^ 2 *
              l2SqProb (dyadicPart L ν_B none) ≤ (p : ℝ) ^ (-5 * (m : ℝ)) := by
            calc (∑ x : TruncRing (ZMod p) m, dyadicPart L ν_A (some i) x) ^ 2 *
                  l2SqProb (dyadicPart L ν_B none)
                ≤ 1 * (p : ℝ) ^ (-5 * (m : ℝ)) :=
                  mul_le_mul hsq1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
              _ = (p : ℝ) ^ (-5 * (m : ℝ)) := one_mul _
          exact le_trans h1 (le_trans h3 hp5_le)
        | some j =>
          by_cases hAne : (A_buck i).Nonempty
          · by_cases hBne : (B_buck j).Nonempty
            · by_cases hA_ub : ((A_buck i).card : ℝ) ≤ (p : ℝ) ^ ((α + ζ₁) * (m : ℝ))
              · by_cases hwB_lb : (p : ℝ) ^ (-(ζ₁ / 2) * (m : ℝ)) ≤ w_B j
                · -- Good pair: apply energy bound since u ∉ BadUnion
                  have hgood : isGoodPair (i, j) := ⟨hAne, hBne, hA_ub, hwB_lb⟩
                  have hu_not_ij : u ∉ BadPair (i, j) := fun h =>
                    hu_not (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, h⟩)
                  have hE_ub : (additiveEnergy (A_buck i) ((B_buck j).image (u * ·)) : ℝ) ≤
                      (p : ℝ) ^ (-η₁ * (m : ℝ)) * ((A_buck i).card : ℝ) * ((B_buck j).card : ℝ) ^ 2 := by
                    simp only [BadPair, hgood, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
                      true_and, not_lt] at hu_not_ij
                    exact hu_not_ij
                  have hf_ub : ∀ x, dyadicPart L ν_A (some i) x ≤
                      if x ∈ A_buck i then (2 : ℝ) ^ (-(i.1 : ℤ)) else 0 := by
                    intro x
                    dsimp only [dyadicPart, A_buck]
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    split_ifs with h
                    · exact h.2
                    · exact le_rfl
                  have hg_ub : ∀ y, dyadicPart L ν_B (some j) y ≤
                      if y ∈ B_buck j then (2 : ℝ) ^ (-(j.1 : ℤ)) else 0 := by
                    intro y
                    dsimp only [dyadicPart, B_buck]
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    split_ifs with h
                    · exact h.2
                    · exact le_rfl
                  have hbuck := l2SqProb_convProb_bucket_le_energy (A_buck i) (B_buck j) hu
                    (le_of_lt (zpow_pos (by norm_num) _)) (le_of_lt (zpow_pos (by norm_num) _))
                    (dyadicPart_nonneg hνA_nn (some i)) hf_ub
                    (dyadicPart_nonneg hνB_nn (some j)) hg_ub
                  have hA_l2 : ((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 * ((A_buck i).card : ℝ) ≤
                      4 * (p : ℝ) ^ ((ζ - α) * (m : ℝ)) := by
                    have h2step : (2 : ℝ) ^ (-(i.1 : ℤ)) = 2 * (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) := by
                      have : -(i.1 : ℤ) = -((i.1 + 1 : ℕ) : ℤ) + 1 := by omega
                      rw [this, zpow_add_one₀ (by norm_num)]; ring
                    have hsum_sq : ((A_buck i).card : ℝ) * ((2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ))) ^ 2 ≤
                        l2SqProb ν_A := by
                      calc ((A_buck i).card : ℝ) * ((2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ))) ^ 2
                          = ∑ _x ∈ A_buck i, ((2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ))) ^ 2 := by
                            rw [Finset.sum_const, nsmul_eq_mul]
                        _ ≤ ∑ x ∈ A_buck i, (ν_A x) ^ 2 :=
                            Finset.sum_le_sum fun x hx =>
                              pow_le_pow_left₀ (le_of_lt (zpow_pos (by norm_num) _))
                                (le_of_lt (Finset.mem_filter.mp hx).2.1) 2
                        _ ≤ l2SqProb ν_A :=
                            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
                    rw [h2step]
                    linarith only [hsum_sq, hνA_l2]
                  have hB_l1 : ((2 : ℝ) ^ (-(j.1 : ℤ))) * ((B_buck j).card : ℝ) ≤ 2 := by
                    have h2step : (2 : ℝ) ^ (-(j.1 : ℤ)) = 2 * (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℤ)) := by
                      have : -(j.1 : ℤ) = -((j.1 + 1 : ℕ) : ℤ) + 1 := by omega
                      rw [this, zpow_add_one₀ (by norm_num)]; ring
                    have hsum_1 : ((B_buck j).card : ℝ) * (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℤ)) ≤ 1 := by
                      rw [← hνB_sum]
                      calc ((B_buck j).card : ℝ) * (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℤ))
                          = ∑ _y ∈ B_buck j, (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℤ)) := by
                            rw [Finset.sum_const, nsmul_eq_mul]
                        _ ≤ ∑ y ∈ B_buck j, ν_B y :=
                            Finset.sum_le_sum fun y hy => le_of_lt (Finset.mem_filter.mp hy).2.1
                        _ ≤ ∑ y : TruncRing (ZMod p) m, ν_B y :=
                            Finset.sum_le_univ_sum_of_nonneg hνB_nn
                    rw [h2step]; linarith only [hsum_1]
                  have hB_sq : ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ 2 * ((B_buck j).card : ℝ) ^ 2 ≤ 4 := by
                    have hnn : 0 ≤ (2 : ℝ) ^ (-(j.1 : ℤ)) * ((B_buck j).card : ℝ) := by
                      have := zpow_pos (by norm_num : (0 : ℝ) < 2) (-(j.1 : ℤ))
                      positivity
                    have hsq := pow_le_pow_left₀ hnn hB_l1 2
                    rw [mul_pow] at hsq
                    linarith only [hsq]
                  have hprod_le : ((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ 2 *
                      ((p : ℝ) ^ (-η₁ * (m : ℝ)) * ((A_buck i).card : ℝ) * ((B_buck j).card : ℝ) ^ 2) ≤
                      16 * (p : ℝ) ^ (-(α + 2 * η) * (m : ℝ)) := by
                    have hrew : ((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ 2 *
                        ((p : ℝ) ^ (-η₁ * (m : ℝ)) * ((A_buck i).card : ℝ) * ((B_buck j).card : ℝ) ^ 2) =
                        (p : ℝ) ^ (-η₁ * (m : ℝ)) *
                          (((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 * ((A_buck i).card : ℝ)) *
                          (((2 : ℝ) ^ (-(j.1 : ℤ))) ^ 2 * ((B_buck j).card : ℝ) ^ 2) := by ring
                    rw [hrew]
                    have h1 : (p : ℝ) ^ (-η₁ * (m : ℝ)) *
                        (((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 * ((A_buck i).card : ℝ)) *
                        (((2 : ℝ) ^ (-(j.1 : ℤ))) ^ 2 * ((B_buck j).card : ℝ) ^ 2) ≤
                        (p : ℝ) ^ (-η₁ * (m : ℝ)) * (4 * (p : ℝ) ^ ((ζ - α) * (m : ℝ))) * 4 := by
                      have hnnA : 0 ≤ ((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 * ((A_buck i).card : ℝ) := by positivity
                      have hnnB : 0 ≤ ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ 2 * ((B_buck j).card : ℝ) ^ 2 := by positivity
                      have hm1 := mul_le_mul_of_nonneg_left hA_l2
                        (le_of_lt (Real.rpow_pos_of_pos hp_pos (-η₁ * (m : ℝ))))
                      exact mul_le_mul hm1 hB_sq hnnB (by positivity)
                    have h2 : (p : ℝ) ^ (-η₁ * (m : ℝ)) * (4 * (p : ℝ) ^ ((ζ - α) * (m : ℝ))) * 4 =
                        16 * (p : ℝ) ^ (-(α + η₁ - ζ) * (m : ℝ)) := by
                      have hr : (p : ℝ) ^ (-η₁ * (m : ℝ)) * (p : ℝ) ^ ((ζ - α) * (m : ℝ)) =
                          (p : ℝ) ^ (-(α + η₁ - ζ) * (m : ℝ)) := by
                        rw [← Real.rpow_add hp_pos]; congr 1; ring
                      rw [← hr]; ring
                    have hexp : -(α + η₁ - ζ) * (m : ℝ) ≤ -(α + 2 * η) * (m : ℝ) := by
                      nlinarith only [hη_le_η₁, hζ_le_η₁, hη₁_pos, hm_pos]
                    calc _ ≤ 16 * (p : ℝ) ^ (-(α + η₁ - ζ) * (m : ℝ)) := by linarith only [h1, h2]
                      _ ≤ 16 * (p : ℝ) ^ (-(α + 2 * η) * (m : ℝ)) :=
                          mul_le_mul_of_nonneg_left
                            (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp) (by norm_num)
                  exact le_trans hbuck (le_trans
                    (mul_le_mul_of_nonneg_left hE_ub (by positivity)) hprod_le)
                · -- Small B_j mass: Young's inequality against l2SqProb ν_A
                  push Not at hwB_lb
                  have h1 := l2SqProb_convProb_le_left (f := dyadicPart L ν_A (some i))
                    (g := mulPush u (dyadicPart L ν_B (some j)))
                    (mulPush_nonneg u (dyadicPart_nonneg hνB_nn (some j)))
                  have hl2A : l2SqProb (dyadicPart L ν_A (some i)) ≤ l2SqProb ν_A :=
                    Finset.sum_le_sum fun x _ =>
                      pow_le_pow_left₀ (dyadicPart_nonneg hνA_nn (some i) x)
                        (dyadicPart_le hνA_nn (some i) x) 2
                  have hsumB_eq : ∑ y : TruncRing (ZMod p) m, mulPush u (dyadicPart L ν_B (some j)) y = w_B j := by
                    rw [mulPush_sum]
                    dsimp only [w_B, dyadicPart, B_buck]
                    rw [Finset.sum_filter]
                  rw [hsumB_eq] at h1
                  have hwB_nn : 0 ≤ w_B j := Finset.sum_nonneg fun y _ => hνB_nn y
                  have hsqB : (w_B j) ^ 2 ≤ (p : ℝ) ^ (-ζ₁ * (m : ℝ)) := by
                    have hsq := pow_le_pow_left₀ hwB_nn (le_of_lt hwB_lb) 2
                    have hr : ((p : ℝ) ^ (-(ζ₁ / 2) * (m : ℝ))) ^ 2 = (p : ℝ) ^ (-ζ₁ * (m : ℝ)) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; push_cast; ring
                    rwa [hr] at hsq
                  have h2 : l2SqProb (dyadicPart L ν_A (some i)) * (w_B j) ^ 2 ≤
                      (p : ℝ) ^ (-(α + ζ₁ - ζ) * (m : ℝ)) := by
                    calc l2SqProb (dyadicPart L ν_A (some i)) * (w_B j) ^ 2
                        ≤ (p : ℝ) ^ ((ζ - α) * (m : ℝ)) * (p : ℝ) ^ (-ζ₁ * (m : ℝ)) :=
                          mul_le_mul (le_trans hl2A hνA_l2) hsqB (sq_nonneg _)
                            (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
                      _ = (p : ℝ) ^ (-(α + ζ₁ - ζ) * (m : ℝ)) := by
                          rw [← Real.rpow_add hp_pos]; congr 1; ring
                  have hexp : -(α + ζ₁ - ζ) * (m : ℝ) ≤ -(α + 2 * η) * (m : ℝ) := by
                    nlinarith only [hη_le_ζ₁, hζ_le_ζ₁, hζ₁_pos, hm_pos]
                  have h3 := Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp
                  have hnn := le_of_lt (Real.rpow_pos_of_pos hp_pos (-(α + 2 * η) * (m : ℝ)))
                  linarith only [h1, h2, h3, hnn]
              · -- Large |A_i|: automatic L2 bound 4 / |A_i|
                push Not at hA_ub
                have h1 := l2SqProb_convProb_le_left (f := dyadicPart L ν_A (some i))
                  (g := mulPush u (dyadicPart L ν_B (some j)))
                  (mulPush_nonneg u (dyadicPart_nonneg hνB_nn (some j)))
                have hsqB : (∑ y : TruncRing (ZMod p) m, mulPush u (dyadicPart L ν_B (some j)) y) ^ 2 ≤ 1 := by
                  have hnn : 0 ≤ ∑ y : TruncRing (ZMod p) m, mulPush u (dyadicPart L ν_B (some j)) y :=
                    Finset.sum_nonneg fun y _ => mulPush_nonneg u (dyadicPart_nonneg hνB_nn (some j)) y
                  nlinarith only [hsumB_le1, hnn]
                have hA_pos : (0 : ℝ) < ((A_buck i).card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
                have h2step : (2 : ℝ) ^ (-(i.1 : ℤ)) = 2 * (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) := by
                  have : -(i.1 : ℤ) = -((i.1 + 1 : ℕ) : ℤ) + 1 := by omega
                  rw [this, zpow_add_one₀ (by norm_num)]; ring
                have hA_l1 : ((A_buck i).card : ℝ) * (2 : ℝ) ^ (-(i.1 : ℤ)) ≤ 2 := by
                  have hsum1 : ((A_buck i).card : ℝ) * (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) ≤ 1 := by
                    rw [← hνA_sum]
                    calc ((A_buck i).card : ℝ) * (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ))
                        = ∑ _x ∈ A_buck i, (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                      _ ≤ ∑ x ∈ A_buck i, ν_A x :=
                          Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2.1
                      _ ≤ ∑ x : TruncRing (ZMod p) m, ν_A x :=
                          Finset.sum_le_univ_sum_of_nonneg hνA_nn
                  rw [h2step]; linarith only [hsum1]
                have hl2_Ai : l2SqProb (dyadicPart L ν_A (some i)) ≤ 4 / ((A_buck i).card : ℝ) := by
                  have hle1 : l2SqProb (dyadicPart L ν_A (some i)) ≤
                      ((A_buck i).card : ℝ) * ((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 := by
                    calc l2SqProb (dyadicPart L ν_A (some i))
                        = ∑ x ∈ A_buck i, (ν_A x) ^ 2 := by
                          unfold l2SqProb
                          dsimp only [dyadicPart, A_buck]
                          rw [Finset.sum_filter]
                          apply Finset.sum_congr rfl
                          intro x _; split_ifs <;> simp
                      _ ≤ ∑ _x ∈ A_buck i, ((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 :=
                          Finset.sum_le_sum fun x hx =>
                            pow_le_pow_left₀ (hνA_nn x) (Finset.mem_filter.mp hx).2.2 2
                      _ = ((A_buck i).card : ℝ) * ((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                  have hle2 : ((A_buck i).card : ℝ) * ((2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 ≤
                      4 / ((A_buck i).card : ℝ) := by
                    rw [le_div_iff₀ hA_pos]
                    have hsq : (((A_buck i).card : ℝ) * (2 : ℝ) ^ (-(i.1 : ℤ))) ^ 2 ≤ 4 := by
                      have hnn : 0 ≤ ((A_buck i).card : ℝ) * (2 : ℝ) ^ (-(i.1 : ℤ)) := by
                        have := zpow_pos (by norm_num : (0 : ℝ) < 2) (-(i.1 : ℤ))
                        positivity
                      have := pow_le_pow_left₀ hnn hA_l1 2
                      linarith only [this]
                    nlinarith only [hsq]
                  exact le_trans hle1 hle2
                have hdiv_le : 4 / ((A_buck i).card : ℝ) ≤ 4 * (p : ℝ) ^ (-(α + ζ₁) * (m : ℝ)) := by
                  rw [show -(α + ζ₁) * (m : ℝ) = -((α + ζ₁) * (m : ℝ)) by ring,
                    Real.rpow_neg (le_of_lt hp_pos), ← div_eq_mul_inv]
                  exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hp_pos _) (le_of_lt hA_ub)
                have hexp : -(α + ζ₁) * (m : ℝ) ≤ -(α + 2 * η) * (m : ℝ) := by
                  nlinarith only [hη_le_ζ₁, hζ₁_pos, hm_pos]
                have h3 : 4 * (p : ℝ) ^ (-(α + ζ₁) * (m : ℝ)) ≤
                    16 * (p : ℝ) ^ (-(α + 2 * η) * (m : ℝ)) := by
                  have hpow := Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp
                  have hnn := le_of_lt (Real.rpow_pos_of_pos hp_pos (-(α + 2 * η) * (m : ℝ)))
                  linarith only [hpow, hnn]
                have h4 : l2SqProb (dyadicPart L ν_A (some i)) *
                    (∑ y : TruncRing (ZMod p) m, mulPush u (dyadicPart L ν_B (some j)) y) ^ 2 ≤
                    l2SqProb (dyadicPart L ν_A (some i)) := by
                  have hnn : 0 ≤ l2SqProb (dyadicPart L ν_A (some i)) :=
                    Finset.sum_nonneg fun _ _ => sq_nonneg _
                  nlinarith only [hsqB, hnn]
                exact le_trans h1 (le_trans h4 (le_trans hl2_Ai (le_trans hdiv_le h3)))
            · -- Empty B_j
              have hzero : dyadicPart L ν_B (some j) = 0 := by
                funext y
                dsimp only [dyadicPart]
                split_ifs with h
                · exact (hBne ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).elim
                · rfl
              have hconv0 : convProb (dyadicPart L ν_A (some i)) (mulPush u (dyadicPart L ν_B (some j))) = 0 := by
                funext z; simp [convProb, mulPush, hzero]
              rw [hconv0]
              simp only [l2SqProb, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, Finset.sum_const_zero]
              positivity
          · -- Empty A_i
            have hzero : dyadicPart L ν_A (some i) = 0 := by
              funext x
              dsimp only [dyadicPart]
              split_ifs with h
              · exact (hAne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).elim
              · rfl
            have hconv0 : convProb (dyadicPart L ν_A (some i)) (mulPush u (dyadicPart L ν_B (some j))) = 0 := by
              funext z; simp [convProb, hzero]
            rw [hconv0]
            simp only [l2SqProb, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, Finset.sum_const_zero]
            positivity
    rw [hdecomp]
    have hcard_opt : (Fintype.card (Option (Fin L) × Option (Fin L)) : ℝ) = ((L : ℝ) + 1) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      push_cast; ring
    have hpoly4_le : 16 * ((L : ℝ) + 1) ^ 4 ≤ (p : ℝ) ^ (η * (m : ℝ)) := by
      have hm_p4 : m_poly4 ≤ m :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
      calc 16 * ((L : ℝ) + 1) ^ 4
          ≤ 16 * (C_L * ((m : ℝ) + 1)) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL_le_CL 4) (by norm_num)
        _ = (16 * C_L ^ 4) * ((m : ℝ) + 1) ^ 4 := by rw [mul_pow]; ring
        _ ≤ (p : ℝ) ^ (η * (m : ℝ)) := hm_poly4 m hm_p4
    calc l2SqProb (fun z => ∑ pair : Option (Fin L) × Option (Fin L),
            convProb (dyadicPart L ν_A pair.1) (mulPush u (dyadicPart L ν_B pair.2)) z)
        ≤ ((Finset.univ : Finset (Option (Fin L) × Option (Fin L))).card : ℝ) *
            ∑ pair : Option (Fin L) × Option (Fin L),
              l2SqProb (convProb (dyadicPart L ν_A pair.1) (mulPush u (dyadicPart L ν_B pair.2))) :=
          l2SqProb_sum_le Finset.univ _
      _ ≤ ((L : ℝ) + 1) ^ 2 *
            ∑ _pair : Option (Fin L) × Option (Fin L), (16 * (p : ℝ) ^ (-(α + 2 * η) * (m : ℝ))) := by
          rw [Finset.card_univ, hcard_opt]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pair _ => hpair_bd pair) (sq_nonneg _)
      _ = (16 * ((L : ℝ) + 1) ^ 4) * (p : ℝ) ^ (-(α + 2 * η) * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_opt]; ring
      _ ≤ (p : ℝ) ^ (η * (m : ℝ)) * (p : ℝ) ^ (-(α + 2 * η) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly4_le (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
      _ = (p : ℝ) ^ (-(α + η) * (m : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; congr 1; ring
  -- Deduce both conclusions of Theorem 1.1
  let BadL2 : Finset (TruncRing (ZMod p) m) := Finset.univ.filter (fun u =>
    (p : ℝ) ^ (-(α + η) * (m : ℝ)) < l2SqProb (convProb ν_A (mulPush u ν_B)))
  have htail : ∑ u ∈ BadL2, ν_C u ≤ (p : ℝ) ^ (-κ * (m : ℝ)) := by
    have hsub_wt : ∑ u ∈ BadL2, ν_C u ≤ ∑ u ∈ BadUnion, ν_C u := by
      have hfilt_eq : ∑ u ∈ BadL2.filter (fun u => IsUnit u), ν_C u = ∑ u ∈ BadL2, ν_C u := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _
        split_ifs with hu
        · rfl
        · exact (hνC_unit u hu).symm
      rw [← hfilt_eq]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => hνC_nn u)
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huBad, huUnit⟩
      by_contra hnot
      have hle := hgood_u u huUnit hnot
      have hgt := (Finset.mem_filter.mp huBad).2
      linarith only [hle, hgt]
    exact le_trans hsub_wt hBadUnion_wt
  refine ⟨htail, ?_⟩
  let GoodL2 : Finset (TruncRing (ZMod p) m) := Finset.univ.filter (fun u =>
    ¬ ((p : ℝ) ^ (-(α + η) * (m : ℝ)) < l2SqProb (convProb ν_A (mulPush u ν_B))))
  have hsplit : ∑ u : TruncRing (ZMod p) m, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B)) =
      (∑ u ∈ BadL2, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B))) +
      (∑ u ∈ GoodL2, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B))) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have htriv : ∀ u : TruncRing (ZMod p) m,
      l2SqProb (convProb ν_A (mulPush u ν_B)) ≤ (p : ℝ) ^ ((ζ - α) * (m : ℝ)) := by
    intro u
    have h1 := l2SqProb_convProb_le_left (f := ν_A) (g := mulPush u ν_B) (mulPush_nonneg u hνB_nn)
    rw [mulPush_sum, hνB_sum, one_pow, mul_one] at h1
    exact le_trans h1 hνA_l2
  have hpart_bad : ∑ u ∈ BadL2, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B)) ≤
      (p : ℝ) ^ (-(α + min η (κ / 2) / 2) * (m : ℝ)) := by
    have h1 : ∑ u ∈ BadL2, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B)) ≤
        (p : ℝ) ^ (-κ * (m : ℝ)) * (p : ℝ) ^ ((ζ - α) * (m : ℝ)) := by
      calc ∑ u ∈ BadL2, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B))
          ≤ ∑ u ∈ BadL2, ν_C u * (p : ℝ) ^ ((ζ - α) * (m : ℝ)) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (htriv u) (hνC_nn u)
        _ = (∑ u ∈ BadL2, ν_C u) * (p : ℝ) ^ ((ζ - α) * (m : ℝ)) := by rw [← Finset.sum_mul]
        _ ≤ (p : ℝ) ^ (-κ * (m : ℝ)) * (p : ℝ) ^ ((ζ - α) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right htail (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
    rw [← Real.rpow_add hp_pos] at h1
    have hζ_le_k4 : ζ ≤ κ / 4 := by
      have h1 : min η (κ / 2) / 2 ≤ (κ / 2) / 2 :=
        div_le_div_of_nonneg_right (min_le_right η (κ / 2)) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hζ_le_min, h1]
    have hmin_le_k4 : min η (κ / 2) / 2 ≤ κ / 4 := by
      have h1 : min η (κ / 2) / 2 ≤ (κ / 2) / 2 :=
        div_le_div_of_nonneg_right (min_le_right η (κ / 2)) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h1]
    have hexp : -κ * (m : ℝ) + (ζ - α) * (m : ℝ) ≤ -(α + min η (κ / 2) / 2) * (m : ℝ) := by
      nlinarith only [hζ_le_k4, hmin_le_k4, hκ_pos, hm_pos]
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp)
  have hpart_good : ∑ u ∈ GoodL2, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B)) ≤
      (p : ℝ) ^ (-(α + min η (κ / 2) / 2) * (m : ℝ)) := by
    have hsum_le1 : ∑ u ∈ GoodL2, ν_C u ≤ 1 := by
      rw [← hνC_sum]; exact Finset.sum_le_univ_sum_of_nonneg hνC_nn
    have h1 : ∑ u ∈ GoodL2, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B)) ≤
        (p : ℝ) ^ (-(α + η) * (m : ℝ)) := by
      calc ∑ u ∈ GoodL2, ν_C u * l2SqProb (convProb ν_A (mulPush u ν_B))
          ≤ ∑ u ∈ GoodL2, ν_C u * (p : ℝ) ^ (-(α + η) * (m : ℝ)) :=
            Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (not_lt.mp (Finset.mem_filter.mp hu).2) (hνC_nn u)
        _ = (∑ u ∈ GoodL2, ν_C u) * (p : ℝ) ^ (-(α + η) * (m : ℝ)) := by rw [← Finset.sum_mul]
        _ ≤ 1 * (p : ℝ) ^ (-(α + η) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_le1 (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
        _ = (p : ℝ) ^ (-(α + η) * (m : ℝ)) := one_mul _
    have hmin_le_η : min η (κ / 2) / 2 ≤ η := by
      have := min_le_left η (κ / 2)
      linarith only [this, hη_pos]
    have hexp : -(α + η) * (m : ℝ) ≤ -(α + min η (κ / 2) / 2) * (m : ℝ) := by
      nlinarith only [hmin_le_η, hm_pos]
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp)
  rw [hsplit]
  linarith only [hpart_bad, hpart_good]

end UnconditionalL2Flattening

/-!
# Part 4: Exact `π_{m-2r}` Valuation-Doubling Ruzsa Bridge & Single-Scale Sum-Product
-/

section ValuationDoublingAndSumProduct

/-- Shift-and-truncate map `x ↦ π_{m-2r}(t^{-r} x)` sending valuation-`r` elements of
`TruncRing F m` to units of `TruncRing F (m - 2 * r)`. -/
def unitShiftDiv {F : Type*} {m : ℕ} (r : ℕ) (hr : 2 * r ≤ m)
    (x : TruncRing F m) : TruncRing F (m - 2 * r) :=
  ⟨fun j => x.coeff ⟨j.1 + r, by omega⟩⟩

/-- Valuation-doubling shift map `z ↦ π_{m-2r}(t^{-2r} z)` for products of valuation-`r`
elements in `TruncRing F m`. -/
def mulShiftDiv {F : Type*} {m : ℕ} (r : ℕ) (hr : 2 * r ≤ m)
    (z : TruncRing F m) : TruncRing F (m - 2 * r) :=
  ⟨fun k => z.coeff ⟨k.1 + 2 * r, by omega⟩⟩

private lemma unitShiftDiv_add {F : Type*} [Add F] {m : ℕ} (r : ℕ) (hr : 2 * r ≤ m)
    (x y : TruncRing F m) :
    unitShiftDiv r hr (x + y) = unitShiftDiv r hr x + unitShiftDiv r hr y := by
  ext j; rfl

private lemma mulShiftDiv_mul_of_val_ge {F : Type*} [CommRing F] {m : ℕ} (r : ℕ) (hr : 2 * r ≤ m)
    {x y : TruncRing F m}
    (hx : ∀ j : Fin m, j.1 < r → x.coeff j = 0)
    (hy : ∀ j : Fin m, j.1 < r → y.coeff j = 0) :
    mulShiftDiv r hr (x * y) = unitShiftDiv r hr x * unitShiftDiv r hr y := by
  ext k
  simp only [mulShiftDiv, unitShiftDiv, TruncRing.mul_coeff]
  let S : Finset (Fin (k.1 + 2 * r + 1)) :=
    Finset.univ.filter (fun i => r ≤ i.1 ∧ i.1 ≤ k.1 + r)
  have hsub : ∑ i : Fin (k.1 + 2 * r + 1),
      x.coeff ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩ *
      y.coeff ⟨k.1 + 2 * r - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩ =
      ∑ i ∈ S,
        x.coeff ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩ *
        y.coeff ⟨k.1 + 2 * r - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hiS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hiS
    rcases hiS with hlt | hgt
    · rw [hx ⟨i.1, _⟩ hlt, zero_mul]
    · rw [hy ⟨k.1 + 2 * r - i.1, _⟩ (by dsimp only; omega), mul_zero]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun (j : Fin (k.1 + 1)) _ => (⟨j.1 + r, by omega⟩ : Fin (k.1 + 2 * r + 1)))
    ?_ ?_ ?_ ?_
  · intro j _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
  · intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  · intro j _
    congr 2
    exact Fin.ext (by dsimp only; omega)

private lemma ruzsa_add_le_add_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U V W : Finset G) :
    (U + W).card * V.card ≤ (U + V).card * (V - W).card := by
  let rep : G → G × G := fun s =>
    if hs : s ∈ U + W then
      let h := Finset.mem_add.mp hs
      let u := Classical.choose h
      let h1 := Classical.choose_spec h
      let w := Classical.choose h1.2
      (u, w)
    else (0, 0)
  have hrep : ∀ s ∈ U + W, (rep s).1 ∈ U ∧ (rep s).2 ∈ W ∧ (rep s).1 + (rep s).2 = s := by
    intro s hs
    dsimp only [rep]
    simp only [hs, ↓reduceDIte]
    set h := Finset.mem_add.mp hs
    set h1 := Classical.choose_spec h
    set h2 := Classical.choose_spec h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  rw [← Finset.card_product, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => ((rep p.1).1 + p.2, p.2 - (rep p.1).2)) ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hr := hrep p.1 hp1
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.add_mem_add hr.1 hp2, Finset.sub_mem_sub hp2 hr.2.1⟩)
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (hrep p₁.1 (Finset.mem_product.mp hp₁).1).2.2
    have h2 := (hrep p₂.1 (Finset.mem_product.mp hp₂).1).2.2
    simp only [Prod.mk.injEq] at hEq
    have hs : p₁.1 = p₂.1 := by
      calc p₁.1 = (rep p₁.1).1 + (rep p₁.1).2 := h1.symm
        _ = ((rep p₁.1).1 + p₁.2) - (p₁.2 - (rep p₁.1).2) := by abel
        _ = ((rep p₂.1).1 + p₂.2) - (p₂.2 - (rep p₂.1).2) := by rw [hEq.1, hEq.2]
        _ = (rep p₂.1).1 + (rep p₂.1).2 := by abel
        _ = p₂.1 := h2
    have hv : p₁.2 = p₂.2 := by
      have hfst := hEq.1
      rw [hs] at hfst
      exact add_left_cancel hfst
    exact Prod.ext hs hv

private lemma ruzsa_sub_le_add_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U V W : Finset G) :
    (U - W).card * V.card ≤ (U + V).card * (V + W).card := by
  let rep : G → G × G := fun d =>
    if hd : d ∈ U - W then
      let h := Finset.mem_sub.mp hd
      let u := Classical.choose h
      let h1 := Classical.choose_spec h
      let w := Classical.choose h1.2
      (u, w)
    else (0, 0)
  have hrep : ∀ d ∈ U - W, (rep d).1 ∈ U ∧ (rep d).2 ∈ W ∧ (rep d).1 - (rep d).2 = d := by
    intro d hd
    dsimp only [rep]
    simp only [hd, ↓reduceDIte]
    set h := Finset.mem_sub.mp hd
    set h1 := Classical.choose_spec h
    set h2 := Classical.choose_spec h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  rw [← Finset.card_product, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => ((rep p.1).1 + p.2, p.2 + (rep p.1).2)) ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hr := hrep p.1 hp1
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.add_mem_add hr.1 hp2, Finset.add_mem_add hp2 hr.2.1⟩)
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (hrep p₁.1 (Finset.mem_product.mp hp₁).1).2.2
    have h2 := (hrep p₂.1 (Finset.mem_product.mp hp₂).1).2.2
    simp only [Prod.mk.injEq] at hEq
    have hd : p₁.1 = p₂.1 := by
      calc p₁.1 = (rep p₁.1).1 - (rep p₁.1).2 := h1.symm
        _ = ((rep p₁.1).1 + p₁.2) - (p₁.2 + (rep p₁.1).2) := by abel
        _ = ((rep p₂.1).1 + p₂.2) - (p₂.2 + (rep p₂.1).2) := by rw [hEq.1, hEq.2]
        _ = (rep p₂.1).1 - (rep p₂.1).2 := by abel
        _ = p₂.1 := h2
    have hv : p₁.2 = p₂.2 := by
      have hfst := hEq.1
      rw [hd] at hfst
      exact add_left_cancel hfst
    exact Prod.ext hd hv

private lemma card_pow_four_le_card_add_mul_energy {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) :
    (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 ≤ ((A + B).card : ℝ) * (additiveEnergy A B : ℝ) := by
  have hsum : ∑ s ∈ A + B, sumRep A B s = A.card * B.card := by
    unfold sumRep
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ p ∈ A ×ˢ B, (∑ s ∈ A + B, if p.1 + p.2 = s then 1 else 0) = 1 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.sum_ite_eq]
      simp [Finset.add_mem_add h1 h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A + B) (fun _ => (1 : ℝ)) (fun s => (sumRep A B s : ℝ))
  have hsum_r : ∑ s ∈ A + B, (sumRep A B s : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast hsum
  have hE_r : ∑ s ∈ A + B, (sumRep A B s : ℝ) ^ 2 = (additiveEnergy A B : ℝ) := by
    unfold additiveEnergy; push_cast; rfl
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum_r, hE_r, mul_pow] at hcs
  exact hcs

/-- **Exact `π_{m-2r}` Valuation-Doubling & Six-Line Ruzsa Bridge (Section 5.2, Steps 2–3)**:
Maps a constant-valuation slice `A' ⊆ TruncRing (ZMod p) m` (with `valIndex x = r`, `2r < m`)
into the unit group of `TruncRing (ZMod p) (m - 2r)` via `unitShiftDiv`, preserving additive
and multiplicative doubling (`(A₂ + A₂).card ≤ (A' + A').card`, `(A₂ * A₂).card ≤ (A' * A').card`),
ball-Frostman bounds, and extracting via Cauchy-Schwarz + Ruzsa triangle inequality a dense unit
set `C ⊆ R_{m-2r}^\times` of non-expanding multipliers `|A₂ + u A₂| ≤ 2 K₁^4 |A₂|`. -/
theorem discrete_sum_product_to_abc_bridge
    {p m : ℕ} [Fact p.Prime] (r : ℕ) (h2r : 2 * r < m)
    (A' : Finset (TruncRing (ZMod p) m)) (hA'_ne : A'.Nonempty)
    (hval : ∀ x ∈ A', TruncRing.valIndex x = r)
    {K₁ : ℝ} (hK₁ : 1 ≤ K₁)
    (hadd_K₁ : ((A' + A').card : ℝ) ≤ K₁ * ((A'.image (unitShiftDiv r (le_of_lt h2r))).card : ℝ))
    (hmul_K₁ : ((A' * A').card : ℝ) ≤ K₁ * ((A'.image (unitShiftDiv r (le_of_lt h2r))).card : ℝ)) :
    let m' : ℕ := m - 2 * r
    let A₂ : Finset (TruncRing (ZMod p) m') := A'.image (unitShiftDiv r (le_of_lt h2r))
    A₂.Nonempty ∧
    (∀ u ∈ A₂, IsUnit u) ∧
    A'.card ≤ p ^ r * A₂.card ∧
    (A₂ + A₂).card ≤ (A' + A').card ∧
    (A₂ * A₂).card ≤ (A' * A').card ∧
    (∀ (j : ℕ) (hj : j ≤ m') (b : TruncRing (ZMod p) m'),
      (A₂ ∩ TruncRing.ballTR j hj b).Nonempty →
      ∃ x₀ ∈ A', (A₂ ∩ TruncRing.ballTR j hj b).card ≤
        (A' ∩ TruncRing.ballTR (j + r) (by omega) x₀).card) ∧
    (∃ (c₁ : TruncRing (ZMod p) m') (C : Finset (TruncRing (ZMod p) m')),
      c₁ ∈ A₂ ∧ C.Nonempty ∧
      (∀ u ∈ C, IsUnit u) ∧
      (A₂.card : ℝ) / (2 * K₁) ≤ (C.card : ℝ) ∧
      (∀ u ∈ C, ((A₂ + A₂.image (u * ·)).card : ℝ) ≤ 2 * K₁ ^ 4 * (A₂.card : ℝ)) ∧
      (∀ (j : ℕ) (hj : j ≤ m') (b : TruncRing (ZMod p) m'),
        ((C ∩ TruncRing.ballTR j hj b).card : ℝ) ≤
          ((A₂ ∩ TruncRing.ballTR j hj (c₁ * b)).card : ℝ))) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  intro m' A₂
  have hm'_pos : 0 < m' := by dsimp only [m']; omega
  have hA₂_ne : A₂.Nonempty := hA'_ne.image _
  -- 1. Every element of A₂ is a unit
  have hA₂_unit : ∀ u ∈ A₂, IsUnit u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rw [TruncRing.unit_iff_coeff_zero_ne_zero hm'_pos]
    have hv := (TruncRing.valIndex_eq_iff (by omega : r < m)).mp (hval x hx)
    simpa only [unitShiftDiv, zero_add] using hv.2
  -- 2. Fiber bound |A'| ≤ p^r |A₂|
  have hfiber_bound : A'.card ≤ p ^ r * A₂.card := by
    have hpart : A'.card =
        ∑ y ∈ A₂, (A'.filter (fun x => unitShiftDiv r (le_of_lt h2r) x = y)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (t := A₂) (f := unitShiftDiv r (le_of_lt h2r))]
      intro x hx; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [hpart]
    calc ∑ y ∈ A₂, (A'.filter (fun x => unitShiftDiv r (le_of_lt h2r) x = y)).card
        ≤ ∑ _y ∈ A₂, p ^ r := by
          apply Finset.sum_le_sum
          intro y _
          have hinj : Function.Injective
              (fun x : {x // x ∈ A'.filter (fun x => unitShiftDiv r (le_of_lt h2r) x = y)} =>
                (fun i : Fin r => x.1.coeff ⟨m - r + i.1, by omega⟩)) := by
            rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
            rcases Finset.mem_filter.mp hx₁ with ⟨hx₁A, hx₁y⟩
            rcases Finset.mem_filter.mp hx₂ with ⟨hx₂A, hx₂y⟩
            apply Subtype.ext
            ext j
            by_cases hj1 : j.1 < r
            · have h1 := ((TruncRing.valIndex_eq_iff (by omega : r < m)).mp (hval x₁ hx₁A)).1 j hj1
              have h2 := ((TruncRing.valIndex_eq_iff (by omega : r < m)).mp (hval x₂ hx₂A)).1 j hj1
              rw [h1, h2]
            · by_cases hj2 : j.1 < m - r
              · have hproj := congrArg (fun z : TruncRing (ZMod p) m' =>
                    z.coeff ⟨j.1 - r, by dsimp only [m']; omega⟩) (hx₁y.trans hx₂y.symm)
                simp only [unitShiftDiv] at hproj
                have hfin : (⟨j.1 - r + r, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
                rwa [hfin] at hproj
              · have htop := congrFun hEq ⟨j.1 - (m - r), by omega⟩
                dsimp only at htop
                have hfin : (⟨m - r + (j.1 - (m - r)), by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
                rwa [hfin] at htop
          calc (A'.filter (fun x => unitShiftDiv r (le_of_lt h2r) x = y)).card
              = Fintype.card {x // x ∈ A'.filter (fun x => unitShiftDiv r (le_of_lt h2r) x = y)} :=
                (Fintype.card_coe _).symm
            _ ≤ Fintype.card (Fin r → ZMod p) := Fintype.card_le_of_injective _ hinj
            _ = p ^ r := by rw [Fintype.card_fun, ZMod.card p, Fintype.card_fin]
      _ = A₂.card * p ^ r := by rw [Finset.sum_const, smul_eq_mul]
      _ = p ^ r * A₂.card := mul_comm _ _
  -- 3. Additive doubling |A₂ + A₂| ≤ |A' + A'|
  have hadd_le : (A₂ + A₂).card ≤ (A' + A').card := by
    have hsub : A₂ + A₂ ⊆ (A' + A').image (unitShiftDiv r (le_of_lt h2r)) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      exact Finset.mem_image.mpr ⟨x + y, Finset.add_mem_add hx hy, unitShiftDiv_add r _ x y⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  -- 4. Multiplicative doubling |A₂ * A₂| ≤ |A' * A'|
  have hmul_le : (A₂ * A₂).card ≤ (A' * A').card := by
    have hsub : A₂ * A₂ ⊆ (A' * A').image (mulShiftDiv r (le_of_lt h2r)) := by
      intro z hz
      rcases Finset.mem_mul.mp hz with ⟨u, hu, v, hv, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      have hx0 := ((TruncRing.valIndex_eq_iff (by omega : r < m)).mp (hval x hx)).1
      have hy0 := ((TruncRing.valIndex_eq_iff (by omega : r < m)).mp (hval y hy)).1
      exact Finset.mem_image.mpr
        ⟨x * y, Finset.mul_mem_mul hx hy, mulShiftDiv_mul_of_val_ge r _ hx0 hy0⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  -- 5. Ball-Frostman transfer
  have hball_transfer : ∀ (j : ℕ) (hj : j ≤ m') (b : TruncRing (ZMod p) m'),
      (A₂ ∩ TruncRing.ballTR j hj b).Nonempty →
      ∃ x₀ ∈ A', (A₂ ∩ TruncRing.ballTR j hj b).card ≤
        (A' ∩ TruncRing.ballTR (j + r) (by omega) x₀).card := by
    intro j hj b hne
    obtain ⟨y₀, hy₀⟩ := hne
    rcases Finset.mem_inter.mp hy₀ with ⟨hy₀A₂, hy₀B⟩
    rcases Finset.mem_image.mp hy₀A₂ with ⟨x₀, hx₀A', rfl⟩
    refine ⟨x₀, hx₀A', ?_⟩
    let lift : TruncRing (ZMod p) m' → TruncRing (ZMod p) m := fun y =>
      if hy : y ∈ A₂ then (Finset.mem_image.mp hy).choose else 0
    refine Finset.card_le_card_of_injOn lift ?_ ?_
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyA₂, hyB⟩
      have hxA' : lift y ∈ A' := by
        dsimp only [lift]; simp only [hyA₂, ↓reduceDIte]
        exact (Finset.mem_image.mp hyA₂).choose_spec.1
      have hxEq : unitShiftDiv r (le_of_lt h2r) (lift y) = y := by
        dsimp only [lift]; simp only [hyA₂, ↓reduceDIte]
        exact (Finset.mem_image.mp hyA₂).choose_spec.2
      rw [Finset.mem_coe, Finset.mem_inter, TruncRing.mem_ballTR]
      refine ⟨hxA', ?_⟩
      ext i
      simp only [TruncRing.truncProj_coeff]
      by_cases hir : i.1 < r
      · have h1 := ((TruncRing.valIndex_eq_iff (by omega : r < m)).mp (hval (lift y) hxA')).1
          ⟨i.1, by omega⟩ hir
        have h2 := ((TruncRing.valIndex_eq_iff (by omega : r < m)).mp (hval x₀ hx₀A')).1
          ⟨i.1, by omega⟩ hir
        rw [h1, h2]
      · have hyproj : TruncRing.truncProj j hj y =
            TruncRing.truncProj j hj (unitShiftDiv r (le_of_lt h2r) x₀) :=
          ((TruncRing.mem_ballTR j hj b y).mp hyB).trans
            ((TruncRing.mem_ballTR j hj b _).mp hy₀B).symm
        have hc := congrArg (fun z : TruncRing (ZMod p) j => z.coeff ⟨i.1 - r, by omega⟩) hyproj
        rw [← hxEq] at hc
        simp only [TruncRing.truncProj_coeff, unitShiftDiv] at hc
        have hfin : (⟨i.1 - r + r, by omega⟩ : Fin m) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [hfin] at hc
    · intro y₁ hy₁ y₂ hy₂ hEq
      have hy₁A₂ : y₁ ∈ A₂ := (Finset.mem_inter.mp hy₁).1
      have hy₂A₂ : y₂ ∈ A₂ := (Finset.mem_inter.mp hy₂).1
      have h1 : unitShiftDiv r (le_of_lt h2r) (lift y₁) = y₁ := by
        dsimp only [lift]; simp only [hy₁A₂, ↓reduceDIte]
        exact (Finset.mem_image.mp hy₁A₂).choose_spec.2
      have h2 : unitShiftDiv r (le_of_lt h2r) (lift y₂) = y₂ := by
        dsimp only [lift]; simp only [hy₂A₂, ↓reduceDIte]
        exact (Finset.mem_image.mp hy₂A₂).choose_spec.2
      rw [← h1, ← h2, hEq]
  -- 6. Six-line Cauchy-Schwarz and Ruzsa bridge in R_{m'}^\times
  have hadd_A₂ : ((A₂ + A₂).card : ℝ) ≤ K₁ * (A₂.card : ℝ) :=
    le_trans (Nat.cast_le.mpr hadd_le) hadd_K₁
  have hmul_A₂ : ((A₂ * A₂).card : ℝ) ≤ K₁ * (A₂.card : ℝ) :=
    le_trans (Nat.cast_le.mpr hmul_le) hmul_K₁
  have hA₂_pos : (0 : ℝ) < (A₂.card : ℝ) := Nat.cast_pos.mpr hA₂_ne.card_pos
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  let rMul : TruncRing (ZMod p) m' → ℕ :=
    fun z => ((A₂ ×ˢ A₂).filter (fun q => q.1 * q.2 = z)).card
  have hsum_rMul : ∑ z ∈ A₂ * A₂, rMul z = A₂.card * A₂.card := by
    dsimp only [rMul]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ q ∈ A₂ ×ˢ A₂, (∑ z ∈ A₂ * A₂, if q.1 * q.2 = z then 1 else 0) = 1 := by
      intro q hq
      rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
      rw [Finset.sum_ite_eq]; simp [Finset.mul_mem_mul h1 h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product]
  have hquad_eq : ∑ z ∈ A₂ * A₂, (rMul z) ^ 2 =
      ∑ c₁ ∈ A₂, ∑ c ∈ A₂, (A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card := by
    have hL : ∑ z ∈ A₂ * A₂, (rMul z) ^ 2 =
        (((A₂ ×ˢ A₂) ×ˢ (A₂ ×ˢ A₂)).filter (fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2)).card := by
      symm
      rw [Finset.card_eq_sum_card_fiberwise (t := A₂ * A₂) (f := fun p => p.1.1 * p.1.2)]
      · apply Finset.sum_congr rfl
        intro z _
        dsimp only [rMul]
        rw [sq, ← Finset.card_product]
        refine Finset.card_bij (fun p _ => p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.1.1, hp.2⟩, ⟨hp.1.1.2, hp.1.2.symm.trans hp.2⟩⟩
        · intro _ _ _ _ h; exact h
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨p, ⟨⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.trans hp.2.2.symm⟩, hp.1.2⟩, rfl⟩
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mul_mem_mul hp.1.1.1 hp.1.1.2
    have hR : (((A₂ ×ˢ A₂) ×ˢ (A₂ ×ˢ A₂)).filter (fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2)).card =
        ∑ c₁ ∈ A₂, ∑ c ∈ A₂, (A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card := by
      rw [← Finset.sum_product']
      rw [Finset.card_eq_sum_card_fiberwise (t := A₂ ×ˢ A₂) (f := fun p => (p.1.1, p.2.1))]
      · apply Finset.sum_congr rfl
        rintro ⟨c₁, c⟩ hc
        rcases Finset.mem_product.mp hc with ⟨hc₁, hc₂⟩
        have hinj₁ := mulLeft_injective_of_isUnit (hA₂_unit c₁ hc₁)
        have hinj₂ := mulLeft_injective_of_isUnit (hA₂_unit c hc₂)
        refine Finset.card_bij (fun p _ => p.1.1 * p.1.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at hp
          rcases hp with ⟨⟨⟨⟨_, ha₁⟩, ⟨_, ha₂⟩⟩, heq⟩, rfl, rfl⟩
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_image.mpr ⟨p.1.2, ha₁, rfl⟩,
             Finset.mem_image.mpr ⟨p.2.2, ha₂, heq.symm⟩⟩
        · intro p₁ hp₁ p₂ hp₂ hEq
          simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at hp₁ hp₂
          have h11 : p₁.1.1 = p₂.1.1 := hp₁.2.1.trans hp₂.2.1.symm
          have h21 : p₁.2.1 = p₂.2.1 := hp₁.2.2.trans hp₂.2.2.symm
          have h12 : p₁.1.2 = p₂.1.2 := hinj₁ (by
            calc c₁ * p₁.1.2 = p₁.1.1 * p₁.1.2 := by rw [hp₁.2.1]
              _ = p₂.1.1 * p₂.1.2 := hEq
              _ = c₁ * p₂.1.2 := by rw [hp₂.2.1])
          have h22 : p₁.2.2 = p₂.2.2 := hinj₂ (by
            calc c * p₁.2.2 = p₁.2.1 * p₁.2.2 := by rw [hp₁.2.2]
              _ = p₁.1.1 * p₁.1.2 := hp₁.1.2.symm
              _ = p₂.1.1 * p₂.1.2 := hEq
              _ = p₂.2.1 * p₂.2.2 := hp₂.1.2
              _ = c * p₂.2.2 := by rw [hp₂.2.2])
          exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
        · intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hz₁, hz₂⟩
          rcases Finset.mem_image.mp hz₁ with ⟨a₁, ha₁, rfl⟩
          rcases Finset.mem_image.mp hz₂ with ⟨a₂, ha₂, heq⟩
          exact ⟨((c₁, a₁), (c, a₂)),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨hc₁, ha₁⟩, Finset.mem_product.mpr ⟨hc₂, ha₂⟩⟩, heq.symm⟩,
              rfl⟩, rfl⟩
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_product.mpr ⟨hp.1.1.1, hp.1.2.1⟩
    exact hL.trans hR
  have hcs_mul : (A₂.card : ℝ) ^ 3 / K₁ ≤
      ∑ c₁ ∈ A₂, ∑ c ∈ A₂, ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A₂ * A₂) (fun _ => (1 : ℝ)) (fun z => (rMul z : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_r : ∑ z ∈ A₂ * A₂, (rMul z : ℝ) = (A₂.card : ℝ) ^ 2 := by
      have : (∑ z ∈ A₂ * A₂, (rMul z : ℝ)) = (A₂.card : ℝ) * (A₂.card : ℝ) := by
        exact_mod_cast hsum_rMul
      rw [this, sq]
    have hsq_r : ∑ z ∈ A₂ * A₂, (rMul z : ℝ) ^ 2 =
        ∑ c₁ ∈ A₂, ∑ c ∈ A₂, ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ) := by
      exact_mod_cast hquad_eq
    rw [hsum_r, hsq_r] at hcs
    have hstep : (A₂.card : ℝ) ^ 4 ≤
        (K₁ * (A₂.card : ℝ)) *
          ∑ c₁ ∈ A₂, ∑ c ∈ A₂, ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ) := by
      have h1 : (A₂.card : ℝ) ^ 4 = ((A₂.card : ℝ) ^ 2) ^ 2 := by ring
      rw [h1]
      exact le_trans hcs (mul_le_mul_of_nonneg_right hmul_A₂
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    rw [div_le_iff₀ hK₁_pos]
    have hcancel : (A₂.card : ℝ) * (A₂.card : ℝ) ^ 3 ≤
        (A₂.card : ℝ) * ((∑ c₁ ∈ A₂, ∑ c ∈ A₂,
          ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ)) * K₁) := by
      linarith only [hstep]
    exact le_of_mul_le_mul_left hcancel hA₂_pos
  -- Pick c₁ ∈ A₂ by averaging
  have hex_c₁ : ∃ c₁ ∈ A₂, (A₂.card : ℝ) ^ 2 / K₁ ≤
      ∑ c ∈ A₂, ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hA₂_ne hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have heq : (A₂.card : ℝ) * ((A₂.card : ℝ) ^ 2 / K₁) = (A₂.card : ℝ) ^ 3 / K₁ := by ring
    linarith only [hcs_mul, hlt, heq]
  obtain ⟨c₁, hc₁A₂, hc₁_sum⟩ := hex_c₁
  have hc₁_unit : IsUnit c₁ := hA₂_unit c₁ hc₁A₂
  let C' : Finset (TruncRing (ZMod p) m') := A₂.filter (fun c =>
    (A₂.card : ℝ) / (2 * K₁) ≤ ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ))
  have hC'_card : (A₂.card : ℝ) / (2 * K₁) ≤ (C'.card : ℝ) := by
    let C'_rem := A₂.filter (fun c =>
      ¬ ((A₂.card : ℝ) / (2 * K₁) ≤ ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ)))
    have hsplit := (Finset.sum_filter_add_sum_filter_not A₂
      (fun c => (A₂.card : ℝ) / (2 * K₁) ≤ ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ))
      (fun c => ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ))).symm
    have h1 : ∑ c ∈ C', ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ) ≤
        (C'.card : ℝ) * (A₂.card : ℝ) := by
      calc ∑ c ∈ C', ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ)
          ≤ ∑ _c ∈ C', (A₂.card : ℝ) := Finset.sum_le_sum fun c _ => by
            exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_left) Finset.card_image_le
        _ = (C'.card : ℝ) * (A₂.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ c ∈ C'_rem, ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ) ≤
        (A₂.card : ℝ) * ((A₂.card : ℝ) / (2 * K₁)) := by
      calc ∑ c ∈ C'_rem, ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ)
          ≤ ∑ _c ∈ C'_rem, ((A₂.card : ℝ) / (2 * K₁)) :=
            Finset.sum_le_sum fun c hc => le_of_lt (not_le.mp (Finset.mem_filter.mp hc).2)
        _ = (C'_rem.card : ℝ) * ((A₂.card : ℝ) / (2 * K₁)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A₂.card : ℝ) * ((A₂.card : ℝ) / (2 * K₁)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
              (by positivity)
    have hcomb : ((A₂.card : ℝ) / (2 * K₁)) * (A₂.card : ℝ) ≤ (C'.card : ℝ) * (A₂.card : ℝ) := by
      have hhalf : (A₂.card : ℝ) ^ 2 / K₁ - (A₂.card : ℝ) * ((A₂.card : ℝ) / (2 * K₁)) =
          ((A₂.card : ℝ) / (2 * K₁)) * (A₂.card : ℝ) := by ring
      linarith only [hc₁_sum, hsplit, h1, h2, hhalf]
    exact le_of_mul_le_mul_right hcomb hA₂_pos
  -- Ruzsa bound for every c ∈ C'
  have hC'_ruzsa : ∀ c ∈ C',
      ((A₂.image (c₁ * ·) + A₂.image (c * ·)).card : ℝ) ≤ 2 * K₁ ^ 4 * (A₂.card : ℝ) := by
    intro c hc
    have hcA₂ : c ∈ A₂ := (Finset.mem_filter.mp hc).1
    have hDc_lb : (A₂.card : ℝ) / (2 * K₁) ≤ ((A₂.image (c₁ * ·) ∩ A₂.image (c * ·)).card : ℝ) :=
      (Finset.mem_filter.mp hc).2
    let D_c := A₂.image (c₁ * ·) ∩ A₂.image (c * ·)
    have hr1 : ((A₂.image (c₁ * ·) + A₂.image (c * ·)).card : ℝ) * (D_c.card : ℝ) ≤
        ((A₂ + A₂).card : ℝ) * ((A₂ - A₂).card : ℝ) := by
      have h1 := ruzsa_add_le_add_sub (A₂.image (c₁ * ·)) D_c (A₂.image (c * ·))
      have hsub1 : A₂.image (c₁ * ·) + D_c ⊆ (A₂ + A₂).image (c₁ * ·) := by
        intro z hz
        rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
        rcases Finset.mem_image.mp hx with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).1 with ⟨a₂, ha₂, rfl⟩
        exact Finset.mem_image.mpr ⟨a₁ + a₂, Finset.add_mem_add ha₁ ha₂, by ring⟩
      have hsub2 : D_c - A₂.image (c * ·) ⊆ (A₂ - A₂).image (c * ·) := by
        intro z hz
        rcases Finset.mem_sub.mp hz with ⟨x, hx, y, hy, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨a₂, ha₂, rfl⟩
        exact Finset.mem_image.mpr ⟨a₁ - a₂, Finset.sub_mem_sub ha₁ ha₂, by ring⟩
      have hc1 : (A₂.image (c₁ * ·) + D_c).card ≤ (A₂ + A₂).card :=
        le_trans (Finset.card_le_card hsub1) Finset.card_image_le
      have hc2 : (D_c - A₂.image (c * ·)).card ≤ (A₂ - A₂).card :=
        le_trans (Finset.card_le_card hsub2) Finset.card_image_le
      exact_mod_cast le_trans h1 (Nat.mul_le_mul hc1 hc2)
    have hr2 : ((A₂ - A₂).card : ℝ) * (A₂.card : ℝ) ≤ ((A₂ + A₂).card : ℝ) ^ 2 := by
      have h := ruzsa_sub_le_add_add A₂ A₂ A₂
      rw [← sq] at h; exact_mod_cast h
    have hprod : ((A₂.image (c₁ * ·) + A₂.image (c * ·)).card : ℝ) * (D_c.card : ℝ) * (A₂.card : ℝ) ≤
        K₁ ^ 3 * (A₂.card : ℝ) ^ 3 := by
      calc ((A₂.image (c₁ * ·) + A₂.image (c * ·)).card : ℝ) * (D_c.card : ℝ) * (A₂.card : ℝ)
          ≤ ((A₂ + A₂).card : ℝ) * ((A₂ - A₂).card : ℝ) * (A₂.card : ℝ) :=
            mul_le_mul_of_nonneg_right hr1 (le_of_lt hA₂_pos)
        _ = ((A₂ + A₂).card : ℝ) * (((A₂ - A₂).card : ℝ) * (A₂.card : ℝ)) := by ring
        _ ≤ ((A₂ + A₂).card : ℝ) * ((A₂ + A₂).card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg _)
        _ = ((A₂ + A₂).card : ℝ) ^ 3 := by ring
        _ ≤ (K₁ * (A₂.card : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hadd_A₂ 3
        _ = K₁ ^ 3 * (A₂.card : ℝ) ^ 3 := mul_pow K₁ _ 3
    have hstep1 : ((A₂.image (c₁ * ·) + A₂.image (c * ·)).card : ℝ) * (D_c.card : ℝ) ≤
        K₁ ^ 3 * (A₂.card : ℝ) ^ 2 := by
      have hcancel : (((A₂.image (c₁ * ·) + A₂.image (c * ·)).card : ℝ) * (D_c.card : ℝ)) * (A₂.card : ℝ) ≤
          (K₁ ^ 3 * (A₂.card : ℝ) ^ 2) * (A₂.card : ℝ) := by linarith only [hprod]
      exact le_of_mul_le_mul_right hcancel hA₂_pos
    have hstep2 : ((A₂.image (c₁ * ·) + A₂.image (c * ·)).card : ℝ) * ((A₂.card : ℝ) / (2 * K₁)) ≤
        K₁ ^ 3 * (A₂.card : ℝ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hDc_lb (Nat.cast_nonneg _)) hstep1
    have hfac_pos : 0 < (A₂.card : ℝ) / (2 * K₁) := by positivity
    have hcancel2 : ((A₂.image (c₁ * ·) + A₂.image (c * ·)).card : ℝ) * ((A₂.card : ℝ) / (2 * K₁)) ≤
        (2 * K₁ ^ 4 * (A₂.card : ℝ)) * ((A₂.card : ℝ) / (2 * K₁)) := by
      have heq : (2 * K₁ ^ 4 * (A₂.card : ℝ)) * ((A₂.card : ℝ) / (2 * K₁)) =
          K₁ ^ 3 * (A₂.card : ℝ) ^ 2 := by field_simp [ne_of_gt hK₁_pos]
      linarith only [hstep2, heq]
    exact le_of_mul_le_mul_right hcancel2 hfac_pos
  -- Rescale C := c₁⁻¹ * C'
  let C : Finset (TruncRing (ZMod p) m') := C'.image (fun c => unitInv hc₁_unit * c)
  have hc₁_inv_unit : IsUnit (unitInv hc₁_unit) :=
    isUnit_iff_exists_inv.mpr ⟨c₁, unitInv_mul hc₁_unit⟩
  have hC_card_eq : C.card = C'.card :=
    Finset.card_image_of_injective C' (mulLeft_injective_of_isUnit hc₁_inv_unit)
  have hC_card : (A₂.card : ℝ) / (2 * K₁) ≤ (C.card : ℝ) := by
    rw [hC_card_eq]; exact hC'_card
  have hC_ne : C.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hC_card
    exact_mod_cast hpos
  have hC_unit : ∀ u ∈ C, IsUnit u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
    exact hc₁_inv_unit.mul (hA₂_unit c (Finset.mem_filter.mp hc).1)
  have hC_sumset : ∀ u ∈ C, ((A₂ + A₂.image (u * ·)).card : ℝ) ≤ 2 * K₁ ^ 4 * (A₂.card : ℝ) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
    have hcard_eq : (A₂ + A₂.image ((unitInv hc₁_unit * c) * ·)).card =
        (A₂.image (c₁ * ·) + A₂.image (c * ·)).card := by
      have himg : (A₂ + A₂.image ((unitInv hc₁_unit * c) * ·)).image (c₁ * ·) =
          A₂.image (c₁ * ·) + A₂.image (c * ·) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_add]
        constructor
        · rintro ⟨w, ⟨a₁, ha₁, y, ⟨a₂, ha₂, rfl⟩, rfl⟩, rfl⟩
          refine ⟨c₁ * a₁, ⟨a₁, ha₁, rfl⟩, c * a₂, ⟨a₂, ha₂, rfl⟩, ?_⟩
          calc c₁ * a₁ + c * a₂
              = c₁ * a₁ + ((c₁ * unitInv hc₁_unit) * c) * a₂ := by rw [mul_unitInv hc₁_unit, one_mul]
            _ = c₁ * (a₁ + unitInv hc₁_unit * c * a₂) := by ring
        · rintro ⟨x, ⟨a₁, ha₁, rfl⟩, y, ⟨a₂, ha₂, rfl⟩, rfl⟩
          refine ⟨a₁ + unitInv hc₁_unit * c * a₂,
            ⟨a₁, ha₁, unitInv hc₁_unit * c * a₂, ⟨a₂, ha₂, rfl⟩, rfl⟩, ?_⟩
          calc c₁ * (a₁ + unitInv hc₁_unit * c * a₂)
              = c₁ * a₁ + ((c₁ * unitInv hc₁_unit) * c) * a₂ := by ring
            _ = c₁ * a₁ + c * a₂ := by rw [mul_unitInv hc₁_unit, one_mul]
      rw [← himg, Finset.card_image_of_injective _ (mulLeft_injective_of_isUnit hc₁_unit)]
    rw [hcard_eq]
    exact hC'_ruzsa c hc
  have hC_ball : ∀ (j : ℕ) (hj : j ≤ m') (b : TruncRing (ZMod p) m'),
      ((C ∩ TruncRing.ballTR j hj b).card : ℝ) ≤
        ((A₂ ∩ TruncRing.ballTR j hj (c₁ * b)).card : ℝ) := by
    intro j hj b
    have hnat : (C ∩ TruncRing.ballTR j hj b).card ≤ (A₂ ∩ TruncRing.ballTR j hj (c₁ * b)).card := by
      refine Finset.card_le_card_of_injOn (fun u => c₁ * u) ?_ ?_
      · intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huC, huB⟩
        rcases Finset.mem_image.mp huC with ⟨c, hcC', rfl⟩
        rw [Finset.mem_coe, Finset.mem_inter, TruncRing.mem_ballTR]
        have hcancel : c₁ * (unitInv hc₁_unit * c) = c := by
          rw [← mul_assoc, mul_unitInv hc₁_unit, one_mul]
        dsimp only
        refine ⟨?_, ?_⟩
        · rw [hcancel]; exact (Finset.mem_filter.mp hcC').1
        · rw [RingHom.map_mul (TruncRing.truncProj j hj) c₁ (unitInv hc₁_unit * c),
              RingHom.map_mul (TruncRing.truncProj j hj) c₁ b,
              (TruncRing.mem_ballTR j hj b _).mp huB]
      · intro _ _ _ _ h
        exact mulLeft_injective_of_isUnit hc₁_unit h
    exact_mod_cast hnat
  exact ⟨hA₂_ne, hA₂_unit, hfiber_bound, hadd_le, hmul_le, hball_transfer,
    ⟨c₁, C, hc₁A₂, hC_ne, hC_unit, hC_card, hC_sumset, hC_ball⟩⟩

/-- **Theorem 1.5(ii) Discrete Core (Unconditional Single-Scale Sum-Product over `F_p[t]/(t^m)`)**:
For every prime `p` and every `α ∈ (0, 1) \ {1 / D : D ≥ 2}`, there exist `η_sp, ζ_sp > 0`
and `m₀ ≥ 1` such that every nonempty `(α, ζ_sp)`-Frostman subset `A ⊆ TruncRing (ZMod p) m`
(`m ≥ m₀`) satisfies `max (|A + A|, |A * A|) ≥ p^((α + η_sp) * m)`. -/
theorem unconditional_single_scale_sum_product
    {p : ℕ} [Fact p.Prime] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hnot_unit : ∀ D : ℕ, 2 ≤ D → α ≠ 1 / (D : ℝ)) :
    ∃ (η_sp ζ_sp : ℝ) (m₀ : ℕ),
      0 < η_sp ∧ 0 < ζ_sp ∧ 1 ≤ m₀ ∧
      ∀ (m : ℕ), m₀ ≤ m → ∀ (A : Finset (TruncRing (ZMod p) m)), A.Nonempty →
      (∀ (r : ℕ) (hr : r ≤ m) (x : TruncRing (ZMod p) m),
        ((A ∩ TruncRing.ballTR r hr x).card : ℝ) ≤
          (p : ℝ) ^ (ζ_sp * (m : ℝ) - α * (r : ℝ)) * (A.card : ℝ)) →
      (p : ℝ) ^ ((α + η_sp) * (m : ℝ)) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp_two : 2 ≤ p := hp_prime.two_le
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_two
  have hα_lt_kn : α < alphaKneser α α :=
    (alphaKneser_diag_gt_iff_not_unit_frac hα0 hα1).mpr hnot_unit
  have hα_lt_min : α < min 1 (alphaKneser α α) := lt_min hα1 hα_lt_kn
  set α₀ : ℝ := (α + min 1 (alphaKneser α α)) / 2
  have hα_lt_α₀ : α < α₀ := by dsimp only [α₀]; linarith only [hα_lt_min]
  have hα₀_pos : 0 < α₀ := lt_trans hα0 hα_lt_α₀
  have hα₀_lt : α₀ < min 1 (alphaKneser α α) := by dsimp only [α₀]; linarith only [hα_lt_min]
  obtain ⟨η_A, κ_A, ζ_A, m_A, hηA_pos, hκA_pos, hζA_pos, _hζA_le, hmA_ge1, hsets⟩ :=
    unconditional_single_scale_energy_sets (p := p) (α₀ := α₀) (β := α) (γ := α)
      hα₀_pos hα0 hα0 hα₀_lt
  set δ_A : ℝ := min η_A (min κ_A ζ_A)
  have hδA_pos : 0 < δ_A := lt_min hηA_pos (lt_min hκA_pos hζA_pos)
  have hδA_le_η : δ_A ≤ η_A := min_le_left _ _
  have hδA_le_ζ : δ_A ≤ ζ_A := le_trans (min_le_right _ _) (min_le_right _ _)
  set ζ_sp : ℝ := min (α / 8) (α * δ_A / 168)
  have hζsp_pos : 0 < ζ_sp := lt_min (by positivity) (by positivity)
  have hζ_div_α : ζ_sp / α ≤ 1 / 8 := by
    have h1 : ζ_sp ≤ α / 8 := min_le_left _ _
    rw [div_le_iff₀ hα0]; linarith only [h1]
  have h42ζ : 42 * (ζ_sp / α) ≤ δ_A / 4 := by
    have h1 : ζ_sp ≤ α * δ_A / 168 := min_le_right _ _
    have h2 : ζ_sp / α ≤ δ_A / 168 := by rw [div_le_iff₀ hα0]; linarith only [h1]
    linarith only [h2]
  set η_sp : ℝ := min (δ_A / 40) (1 / 4)
  have hηsp_pos : 0 < η_sp := lt_min (by positivity) (by norm_num)
  have h10η : 10 * η_sp ≤ δ_A / 4 := by
    have h1 : η_sp ≤ δ_A / 40 := min_le_left _ _
    linarith only [h1]
  have hparams : 42 * (ζ_sp / α) + 10 * η_sp ≤ δ_A / 2 := by linarith only [h42ζ, h10η]
  obtain ⟨m_lin, _hm_lin1, hm_lin⟩ :=
    exists_m0_poly_le_rpow (p := p) 1 (A := 2) (c := ζ_sp / α) (by norm_num) (by positivity)
  set m_two : ℕ := Nat.ceil (2 / ζ_sp) + 1
  set m₀ : ℕ := max (max (2 * m_A) 1) (max m_lin m_two)
  have hm₀_ge1 : 1 ≤ m₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨η_sp, ζ_sp, m₀, hηsp_pos, hζsp_pos, hm₀_ge1, ?_⟩
  intro m hm A hAne hA_frost
  by_contra hlt_max
  push Not at hlt_max
  have hAA_lt : ((A + A).card : ℝ) < (p : ℝ) ^ ((α + η_sp) * (m : ℝ)) :=
    lt_of_le_of_lt (le_max_left _ _) hlt_max
  have hAmulA_lt : ((A * A).card : ℝ) < (p : ℝ) ^ ((α + η_sp) * (m : ℝ)) :=
    lt_of_le_of_lt (le_max_right _ _) hlt_max
  have hm1 : 1 ≤ m := le_trans hm₀_ge1 hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hζm_ge2 : 2 ≤ ζ_sp * (m : ℝ) := by
    have h1 : m_two ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    have h2 : 2 / ζ_sp ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (Nat.le_succ _) h1))
    linarith only [(div_le_iff₀ hζsp_pos).mp h2]
  have h2m_le : 2 * (m : ℝ) ≤ (p : ℝ) ^ ((ζ_sp / α) * (m : ℝ)) := by
    have h1 : m_lin ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have h2 := hm_lin m h1
    rw [pow_one] at h2
    linarith only [h2]
  -- Step 1: Automatic size bounds and valuation pruning
  have hA_lb : (p : ℝ) ^ ((α - ζ_sp) * (m : ℝ)) ≤ (A.card : ℝ) := by
    obtain ⟨a₀, ha₀⟩ := hAne
    have hball_m := hA_frost m le_rfl a₀
    have ha₀_mem : a₀ ∈ A ∩ TruncRing.ballTR m le_rfl a₀ :=
      Finset.mem_inter.mpr ⟨ha₀, (TruncRing.mem_ballTR m le_rfl a₀ a₀).mpr rfl⟩
    have hcard_ge1 : (1 : ℝ) ≤ ((A ∩ TruncRing.ballTR m le_rfl a₀).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨a₀, ha₀_mem⟩
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (ζ_sp * (m : ℝ) - α * (m : ℝ)) * (A.card : ℝ) :=
      le_trans hcard_ge1 hball_m
    have hmul := mul_le_mul_of_nonneg_left h1
      (le_of_lt (Real.rpow_pos_of_pos hp_pos ((α - ζ_sp) * (m : ℝ))))
    have hcancel : (p : ℝ) ^ ((α - ζ_sp) * (m : ℝ)) *
        ((p : ℝ) ^ (ζ_sp * (m : ℝ) - α * (m : ℝ)) * (A.card : ℝ)) = (A.card : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add hp_pos]
      have h0 : (α - ζ_sp) * (m : ℝ) + (ζ_sp * (m : ℝ) - α * (m : ℝ)) = 0 := by ring
      rw [h0, Real.rpow_zero, one_mul]
    linarith only [hmul, hcancel]
  have hA_ub : (A.card : ℝ) < (p : ℝ) ^ ((α + η_sp) * (m : ℝ)) := by
    obtain ⟨a₀, ha₀⟩ := hAne
    have hcard_le : A.card ≤ (A + A).card := by
      have himg : A.image (a₀ + ·) ⊆ A + A := fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
        exact Finset.add_mem_add ha₀ ha
      rw [← Finset.card_image_of_injective A (fun _ _ h => add_left_cancel h)]
      exact Finset.card_le_card himg
    exact lt_of_le_of_lt (Nat.cast_le.mpr hcard_le) hAA_lt
  set K : ℝ := (p : ℝ) ^ ((η_sp + ζ_sp) * (m : ℝ))
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hp_pos _
  have hAA_K : ((A + A).card : ℝ) ≤ K * (A.card : ℝ) := by
    have h1 : (p : ℝ) ^ ((α + η_sp) * (m : ℝ)) = K * (p : ℝ) ^ ((α - ζ_sp) * (m : ℝ)) := by
      dsimp only [K]; rw [← Real.rpow_add hp_pos]; congr 1; ring
    have h2 : K * (p : ℝ) ^ ((α - ζ_sp) * (m : ℝ)) ≤ K * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_left hA_lb (le_of_lt hK_pos)
    linarith only [hAA_lt, h1, h2]
  have hAmulA_K : ((A * A).card : ℝ) ≤ K * (A.card : ℝ) := by
    have h1 : (p : ℝ) ^ ((α + η_sp) * (m : ℝ)) = K * (p : ℝ) ^ ((α - ζ_sp) * (m : ℝ)) := by
      dsimp only [K]; rw [← Real.rpow_add hp_pos]; congr 1; ring
    have h2 : K * (p : ℝ) ^ ((α - ζ_sp) * (m : ℝ)) ≤ K * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_left hA_lb (le_of_lt hK_pos)
    linarith only [hAmulA_lt, h1, h2]
  set r_max : ℕ := Nat.ceil ((ζ_sp * (m : ℝ) + 1) / α)
  have hrmax_pos : 1 ≤ r_max := Nat.ceil_pos.mpr (by positivity)
  have hrmax_ub : (r_max : ℝ) < (2 * (ζ_sp / α)) * (m : ℝ) := by
    have h1 : (r_max : ℝ) < (ζ_sp * (m : ℝ) + 1) / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) < 1 / α := (one_lt_div hα0).mpr hα1
    have h3 : (ζ_sp * (m : ℝ) + 1) / α + 1 / α = (ζ_sp * (m : ℝ) + 2) / α := by ring
    have h4 : (ζ_sp * (m : ℝ) + 2) / α ≤ (2 * ζ_sp * (m : ℝ)) / α :=
      div_le_div_of_nonneg_right (by linarith only [hζm_ge2]) (le_of_lt hα0)
    have h5 : (2 * ζ_sp * (m : ℝ)) / α = (2 * (ζ_sp / α)) * (m : ℝ) := by ring
    linarith only [h1, h2, h3, h4, h5]
  have hrmax_lt_q : (r_max : ℝ) < (m : ℝ) / 4 := by
    nlinarith only [hrmax_ub, hζ_div_α, hm_pos]
  have hrmax_le_m : r_max ≤ m := by
    have : (r_max : ℝ) < (m : ℝ) := by linarith only [hrmax_lt_q, hm_pos]
    exact le_of_lt (by exact_mod_cast this)
  have hball_zero : ((A ∩ TruncRing.ballTR r_max hrmax_le_m 0).card : ℝ) ≤ (1 / 2 : ℝ) * (A.card : ℝ) := by
    have hf := hA_frost r_max hrmax_le_m 0
    have hceil : (ζ_sp * (m : ℝ) + 1) / α ≤ (r_max : ℝ) := Nat.le_ceil _
    have hαr : ζ_sp * (m : ℝ) + 1 ≤ α * (r_max : ℝ) := by
      linarith only [(div_le_iff₀ hα0).mp hceil]
    have hpow : (p : ℝ) ^ (ζ_sp * (m : ℝ) - α * (r_max : ℝ)) ≤ 1 / 2 := by
      calc (p : ℝ) ^ (ζ_sp * (m : ℝ) - α * (r_max : ℝ))
          ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (by linarith only [hαr])
        _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp_ge2
        _ = 1 / 2 := by norm_num
    exact le_trans hf (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  -- Pigeonhole over r < r_max
  let A_low : Finset (TruncRing (ZMod p) m) := A \ TruncRing.ballTR r_max hrmax_le_m 0
  have hA_low_card : (1 / 2 : ℝ) * (A.card : ℝ) ≤ (A_low.card : ℝ) := by
    have hpart : A_low.card + (A ∩ TruncRing.ballTR r_max hrmax_le_m 0).card = A.card := by
      rw [Finset.card_sdiff_add_card_inter]
    have hpart_r : (A_low.card : ℝ) + ((A ∩ TruncRing.ballTR r_max hrmax_le_m 0).card : ℝ) =
        (A.card : ℝ) := by exact_mod_cast hpart
    linarith only [hpart_r, hball_zero]
  have hA_low_part : A_low.card =
      ∑ r ∈ Finset.range r_max, (A.filter (fun x => TruncRing.valIndex x = r)).card := by
    have h1 : A_low.card =
        ∑ r ∈ Finset.range r_max, (A_low.filter (fun x => TruncRing.valIndex x = r)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (t := Finset.range r_max) (f := TruncRing.valIndex)]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_range]
      have hnot : x ∉ TruncRing.ballTR r_max hrmax_le_m 0 := (Finset.mem_sdiff.mp hx).2
      rw [TruncRing.mem_ballTR, map_zero, TruncRing.truncProj_eq_zero_iff_valIndex_ge] at hnot
      exact lt_of_not_ge hnot
    rw [h1]
    apply Finset.sum_congr rfl
    intro r hr
    congr 1
    ext x
    simp only [A_low, Finset.mem_filter, Finset.mem_sdiff, TruncRing.mem_ballTR, map_zero,
      TruncRing.truncProj_eq_zero_iff_valIndex_ge]
    have hrr : r < r_max := Finset.mem_range.mp hr
    constructor
    · rintro ⟨⟨hxA, _⟩, hval⟩; exact ⟨hxA, hval⟩
    · rintro ⟨hxA, hval⟩; exact ⟨⟨hxA, by omega⟩, hval⟩
  have hex_r : ∃ r ∈ Finset.range r_max,
      (A.card : ℝ) / (2 * (m : ℝ)) ≤ ((A.filter (fun x => TruncRing.valIndex x = r)).card : ℝ) := by
    have hsum_ge : (r_max : ℝ) * ((A.card : ℝ) / (2 * (m : ℝ))) ≤
        ∑ r ∈ Finset.range r_max, ((A.filter (fun x => TruncRing.valIndex x = r)).card : ℝ) := by
      have hcast : (A_low.card : ℝ) =
          ∑ r ∈ Finset.range r_max, ((A.filter (fun x => TruncRing.valIndex x = r)).card : ℝ) := by
        exact_mod_cast hA_low_part
      rw [← hcast]
      have hrm_le : (r_max : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrmax_le_m
      have h1 : (r_max : ℝ) * ((A.card : ℝ) / (2 * (m : ℝ))) ≤
          (m : ℝ) * ((A.card : ℝ) / (2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hrm_le (by positivity)
      have h2 : (m : ℝ) * ((A.card : ℝ) / (2 * (m : ℝ))) = (1 / 2 : ℝ) * (A.card : ℝ) := by
        field_simp [ne_of_gt hm_pos]
      linarith only [h1, h2, hA_low_card]
    by_contra hall
    push Not at hall
    have hne_rng : (Finset.range r_max).Nonempty := ⟨0, Finset.mem_range.mpr hrmax_pos⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne_rng hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    linarith only [hsum_ge, hlt]
  obtain ⟨r, hr_mem, hA'_card⟩ := hex_r
  have hr_lt : r < r_max := Finset.mem_range.mp hr_mem
  let A' : Finset (TruncRing (ZMod p) m) := A.filter (fun x => TruncRing.valIndex x = r)
  have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
  have hA'_ne : A'.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (A'.card : ℝ) :=
      lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hAne.card_pos) (by positivity)) hA'_card
    exact_mod_cast hpos
  have h2r_lt : 2 * r < m := by
    have h1 : (2 * r : ℝ) < (m : ℝ) / 2 := by
      have hr_r : (r : ℝ) < (r_max : ℝ) := by exact_mod_cast hr_lt
      linarith only [hr_r, hrmax_lt_q]
    have h2 : (2 * r : ℝ) < (m : ℝ) := by linarith only [h1, hm_pos]
    exact_mod_cast h2
  -- Step 2: Scale comparison m' := m - 2r
  set m' : ℕ := m - 2 * r
  have hm'_ge_half : (m : ℝ) / 2 ≤ (m' : ℝ) := by
    have hcast : (m' : ℝ) = (m : ℝ) - 2 * (r : ℝ) := by
      have h1 : m' + 2 * r = m := Nat.sub_add_cancel (le_of_lt h2r_lt)
      have h2 : (m' : ℝ) + 2 * (r : ℝ) = (m : ℝ) := by exact_mod_cast h1
      linarith only [h2]
    have hr_r : (r : ℝ) < (r_max : ℝ) := by exact_mod_cast hr_lt
    linarith only [hcast, hr_r, hrmax_lt_q]
  have hm'_ge_mA : m_A ≤ m' := by
    have h2mA : 2 * m_A ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
    have h1 : (m_A : ℝ) ≤ (m' : ℝ) := by
      have h2 : (2 * m_A : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2mA
      linarith only [h2, hm'_ge_half]
    exact_mod_cast h1
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (le_trans hmA_ge1 hm'_ge_mA)
  have hm_le_2m' : (m : ℝ) ≤ 2 * (m' : ℝ) := by linarith only [hm'_ge_half]
  have hm_le_ratio : (m : ℝ) ≤ (1 + 8 * (ζ_sp / α)) * (m' : ℝ) := by
    have hcast : (m' : ℝ) = (m : ℝ) - 2 * (r : ℝ) := by
      have h1 : m' + 2 * r = m := Nat.sub_add_cancel (le_of_lt h2r_lt)
      have h2 : (m' : ℝ) + 2 * (r : ℝ) = (m : ℝ) := by exact_mod_cast h1
      linarith only [h2]
    have hr_r : (r : ℝ) < (r_max : ℝ) := by exact_mod_cast hr_lt
    have hm'_ge : (1 - 4 * (ζ_sp / α)) * (m : ℝ) ≤ (m' : ℝ) := by
      linarith only [hcast, hr_r, hrmax_ub]
    have hx_le : 4 * (ζ_sp / α) ≤ 1 / 2 := by linarith only [hζ_div_α]
    have hx_nn : 0 ≤ 4 * (ζ_sp / α) := by positivity
    have hprod : 1 ≤ (1 + 8 * (ζ_sp / α)) * (1 - 4 * (ζ_sp / α)) := by
      nlinarith only [hx_le, hx_nn]
    have hfac_nn : 0 ≤ 1 + 8 * (ζ_sp / α) := by linarith only [hx_nn]
    nlinarith only [hm'_ge, hprod, hfac_nn, hm_pos]
  -- Step 2–3: Apply discrete_sum_product_to_abc_bridge
  set K₁ : ℝ := 2 * (m : ℝ) * (p : ℝ) ^ r_max * K
  have hK₁_ge1 : 1 ≤ K₁ := by
    have h2m1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith only [this]
    have hpr1 : (1 : ℝ) ≤ (p : ℝ) ^ r_max := one_le_pow₀ (le_of_lt hp_gt1)
    have hK1 : (1 : ℝ) ≤ K := by
      dsimp only [K]
      calc (1 : ℝ) = (p : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (p : ℝ) ^ ((η_sp + ζ_sp) * (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (by positivity)
    have h12 : (1 : ℝ) ≤ 2 * (m : ℝ) * (p : ℝ) ^ r_max := by nlinarith only [h2m1, hpr1]
    dsimp only [K₁]
    nlinarith only [h12, hK1]
  have hA₂_lb_raw : (A.card : ℝ) ≤
      (2 * (m : ℝ) * (p : ℝ) ^ r_max) * ((A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card : ℝ) := by
    -- We first note fiber bound directly via discrete_sum_product_to_abc_bridge? No, prove 10-line card bound!
    have hpart : A'.card =
        ∑ y ∈ A'.image (unitShiftDiv r (le_of_lt h2r_lt)),
          (A'.filter (fun x => unitShiftDiv r (le_of_lt h2r_lt) x = y)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := unitShiftDiv r (le_of_lt h2r_lt))]
      intro x hx; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hfib : A'.card ≤ p ^ r * (A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card := by
      rw [hpart]
      calc ∑ y ∈ A'.image (unitShiftDiv r (le_of_lt h2r_lt)),
            (A'.filter (fun x => unitShiftDiv r (le_of_lt h2r_lt) x = y)).card
          ≤ ∑ _y ∈ A'.image (unitShiftDiv r (le_of_lt h2r_lt)), p ^ r := by
            apply Finset.sum_le_sum; intro y _
            have hinj : Function.Injective
                (fun x : {x // x ∈ A'.filter (fun x => unitShiftDiv r (le_of_lt h2r_lt) x = y)} =>
                  (fun i : Fin r => x.1.coeff ⟨m - r + i.1, by omega⟩)) := by
              rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
              rcases Finset.mem_filter.mp hx₁ with ⟨hx₁A, hx₁y⟩
              rcases Finset.mem_filter.mp hx₂ with ⟨hx₂A, hx₂y⟩
              have hv1 : TruncRing.valIndex x₁ = r := (Finset.mem_filter.mp hx₁A).2
              have hv2 : TruncRing.valIndex x₂ = r := (Finset.mem_filter.mp hx₂A).2
              apply Subtype.ext; ext j
              by_cases hj1 : j.1 < r
              · rw [((TruncRing.valIndex_eq_iff (by omega : r < m)).mp hv1).1 j hj1,
                    ((TruncRing.valIndex_eq_iff (by omega : r < m)).mp hv2).1 j hj1]
              · by_cases hj2 : j.1 < m - r
                · have hproj := congrArg (fun z : TruncRing (ZMod p) m' =>
                      z.coeff ⟨j.1 - r, by dsimp only [m']; omega⟩) (hx₁y.trans hx₂y.symm)
                  simp only [unitShiftDiv] at hproj
                  have hfin : (⟨j.1 - r + r, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
                  rwa [hfin] at hproj
                · have htop := congrFun hEq ⟨j.1 - (m - r), by omega⟩
                  dsimp only at htop
                  have hfin : (⟨m - r + (j.1 - (m - r)), by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
                  rwa [hfin] at htop
            calc (A'.filter (fun x => unitShiftDiv r (le_of_lt h2r_lt) x = y)).card
                = Fintype.card {x // x ∈ A'.filter (fun x => unitShiftDiv r (le_of_lt h2r_lt) x = y)} :=
                  (Fintype.card_coe _).symm
              _ ≤ Fintype.card (Fin r → ZMod p) := Fintype.card_le_of_injective _ hinj
              _ = p ^ r := by rw [Fintype.card_fun, ZMod.card p, Fintype.card_fin]
        _ = (A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card * p ^ r := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = p ^ r * (A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card := mul_comm _ _
    have hpr_le : (p : ℝ) ^ r ≤ (p : ℝ) ^ r_max :=
      pow_le_pow_right₀ (le_of_lt hp_gt1) (le_of_lt hr_lt)
    have hfib_r : (A'.card : ℝ) ≤ (p : ℝ) ^ r_max * ((A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card : ℝ) := by
      have h1 : (A'.card : ℝ) ≤ (p : ℝ) ^ r * ((A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card : ℝ) := by
        exact_mod_cast hfib
      exact le_trans h1 (mul_le_mul_of_nonneg_right hpr_le (Nat.cast_nonneg _))
    have hmul2m : (A.card : ℝ) ≤ 2 * (m : ℝ) * (A'.card : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mp hA'_card
      linarith only [this]
    have hstep := mul_le_mul_of_nonneg_left hfib_r (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
    linarith only [hmul2m, hstep]
  have hadd_K₁ : ((A' + A').card : ℝ) ≤
      K₁ * ((A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card : ℝ) := by
    have h1 : ((A' + A').card : ℝ) ≤ ((A + A).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add hA'_sub hA'_sub))
    have h2 : K * (A.card : ℝ) ≤ K₁ * ((A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hA₂_lb_raw (le_of_lt hK_pos)
      dsimp only [K₁]; linarith only [this]
    exact le_trans h1 (le_trans hAA_K h2)
  have hmul_K₁ : ((A' * A').card : ℝ) ≤
      K₁ * ((A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card : ℝ) := by
    have h1 : ((A' * A').card : ℝ) ≤ ((A * A).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.mul_subset_mul hA'_sub hA'_sub))
    have h2 : K * (A.card : ℝ) ≤ K₁ * ((A'.image (unitShiftDiv r (le_of_lt h2r_lt))).card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hA₂_lb_raw (le_of_lt hK_pos)
      dsimp only [K₁]; linarith only [this]
    exact le_trans h1 (le_trans hAmulA_K h2)
  obtain ⟨hA₂_ne, _hA₂_unit, _hfib, _hadd_le, _hmul_le, hball_tr,
      ⟨c₁, C, _hc₁A₂, hC_ne, hC_unit, hC_card, hC_sumset, hC_ball⟩⟩ :=
    discrete_sum_product_to_abc_bridge r h2r_lt A' hA'_ne
      (fun x hx => (Finset.mem_filter.mp hx).2) hK₁_ge1 hadd_K₁ hmul_K₁
  let A₂ : Finset (TruncRing (ZMod p) m') := A'.image (unitShiftDiv r (le_of_lt h2r_lt))
  -- Explicit exponent bounds on K₁, A₂, and Frostmanity at scale m'
  have hprmax_le : (p : ℝ) ^ r_max ≤ (p : ℝ) ^ ((2 * (ζ_sp / α)) * (m : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (le_of_lt hrmax_ub)
  have hζ_lt_ζα : ζ_sp ≤ ζ_sp / α := by
    have h1 : ζ_sp * α ≤ ζ_sp * 1 := mul_le_mul_of_nonneg_left (le_of_lt hα1) (le_of_lt hζsp_pos)
    rw [le_div_iff₀ hα0]; linarith only [h1]
  have hK₁_ub : K₁ ≤ (p : ℝ) ^ ((8 * (ζ_sp / α) + 2 * η_sp) * (m' : ℝ)) := by
    have h1 : K₁ ≤ (p : ℝ) ^ ((4 * (ζ_sp / α) + η_sp) * (m : ℝ)) := by
      dsimp only [K₁, K]
      calc 2 * (m : ℝ) * (p : ℝ) ^ r_max * (p : ℝ) ^ ((η_sp + ζ_sp) * (m : ℝ))
          ≤ (p : ℝ) ^ ((ζ_sp / α) * (m : ℝ)) * (p : ℝ) ^ ((2 * (ζ_sp / α)) * (m : ℝ)) *
            (p : ℝ) ^ ((η_sp + ζ_sp) * (m : ℝ)) := by
            have hm1 := mul_le_mul h2m_le hprmax_le (by positivity) (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
            exact mul_le_mul_of_nonneg_right hm1 (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
        _ = (p : ℝ) ^ ((3 * (ζ_sp / α) + η_sp + ζ_sp) * (m : ℝ)) := by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
        _ ≤ (p : ℝ) ^ ((4 * (ζ_sp / α) + η_sp) * (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (by nlinarith only [hζ_lt_ζα, hm_pos])
    have h2 : (4 * (ζ_sp / α) + η_sp) * (m : ℝ) ≤ (8 * (ζ_sp / α) + 2 * η_sp) * (m' : ℝ) := by
      have hnn : 0 ≤ 4 * (ζ_sp / α) + η_sp := by positivity
      have := mul_le_mul_of_nonneg_left hm_le_2m' hnn
      linarith only [this]
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) h2)
  have hA₂_card_ub : (A₂.card : ℝ) ≤ (p : ℝ) ^ ((α + ζ_A) * (m' : ℝ)) := by
    have hleA : (A₂.card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast le_trans Finset.card_image_le (Finset.card_le_card hA'_sub)
    have h1 : (A₂.card : ℝ) ≤ (p : ℝ) ^ ((α + η_sp) * (m : ℝ)) := le_trans hleA (le_of_lt hA_ub)
    have h2 : (α + η_sp) * (m : ℝ) ≤ (α + 8 * (ζ_sp / α) + 2 * η_sp) * (m' : ℝ) := by
      have hstep := mul_le_mul_of_nonneg_left hm_le_ratio (by positivity : 0 ≤ α + η_sp)
      have h8ζ1 : 8 * (ζ_sp / α) ≤ 1 := by linarith only [hζ_div_α]
      have hα_mul : α * (8 * (ζ_sp / α)) ≤ 8 * (ζ_sp / α) := by
        nlinarith only [hα1, hζsp_pos, hζ_div_α, show 0 ≤ 8 * (ζ_sp / α) by positivity]
      have hη_mul : η_sp * (8 * (ζ_sp / α)) ≤ η_sp := by
        nlinarith only [h8ζ1, hηsp_pos]
      have hcoeff : (α + η_sp) * (1 + 8 * (ζ_sp / α)) ≤ α + 8 * (ζ_sp / α) + 2 * η_sp := by
        linarith only [hα_mul, hη_mul]
      rw [← mul_assoc] at hstep
      exact le_trans hstep (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hm'_pos))
    have h3 : α + 8 * (ζ_sp / α) + 2 * η_sp ≤ α + ζ_A := by
      have hζ_nn : 0 ≤ ζ_sp / α := by positivity
      linarith only [hparams, hδA_le_ζ, hζ_nn, hηsp_pos, hδA_pos]
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1)
      (le_trans h2 (mul_le_mul_of_nonneg_right h3 (le_of_lt hm'_pos))))
  have hA₂_frost_sharp : ∀ (j : ℕ) (hj : j ≤ m') (b : TruncRing (ZMod p) m'),
      ((A₂ ∩ TruncRing.ballTR j hj b).card : ℝ) ≤
        (p : ℝ) ^ ((8 * (ζ_sp / α)) * (m' : ℝ) - α * (j : ℝ)) * (A₂.card : ℝ) := by
    intro j hj b
    by_cases hne : (A₂ ∩ TruncRing.ballTR j hj b).Nonempty
    · obtain ⟨x₀, _hx₀, htr⟩ := hball_tr j hj b hne
      have htr_r : ((A₂ ∩ TruncRing.ballTR j hj b).card : ℝ) ≤
          ((A ∩ TruncRing.ballTR (j + r) (by omega) x₀).card : ℝ) := by
        have hsub : A' ∩ TruncRing.ballTR (j + r) (by omega) x₀ ⊆
            A ∩ TruncRing.ballTR (j + r) (by omega) x₀ :=
          Finset.inter_subset_inter_right hA'_sub
        exact_mod_cast le_trans htr (Finset.card_le_card hsub)
      have hf := hA_frost (j + r) (by omega) x₀
      have h2m_pr : 2 * (m : ℝ) * (p : ℝ) ^ r_max ≤ (p : ℝ) ^ ((3 * (ζ_sp / α)) * (m : ℝ)) := by
        calc 2 * (m : ℝ) * (p : ℝ) ^ r_max
            ≤ (p : ℝ) ^ ((ζ_sp / α) * (m : ℝ)) * (p : ℝ) ^ ((2 * (ζ_sp / α)) * (m : ℝ)) :=
              mul_le_mul h2m_le hprmax_le (by positivity) (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
          _ = (p : ℝ) ^ ((3 * (ζ_sp / α)) * (m : ℝ)) := by
              rw [← Real.rpow_add hp_pos]; congr 1; ring
      have hcomb : (p : ℝ) ^ (ζ_sp * (m : ℝ) - α * ((j + r : ℕ) : ℝ)) *
          (2 * (m : ℝ) * (p : ℝ) ^ r_max) ≤
          (p : ℝ) ^ ((8 * (ζ_sp / α)) * (m' : ℝ) - α * (j : ℝ)) := by
        calc (p : ℝ) ^ (ζ_sp * (m : ℝ) - α * ((j + r : ℕ) : ℝ)) * (2 * (m : ℝ) * (p : ℝ) ^ r_max)
            ≤ (p : ℝ) ^ (ζ_sp * (m : ℝ) - α * ((j + r : ℕ) : ℝ)) *
              (p : ℝ) ^ ((3 * (ζ_sp / α)) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left h2m_pr (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
          _ = (p : ℝ) ^ ((ζ_sp + 3 * (ζ_sp / α)) * (m : ℝ) - α * (j : ℝ) - α * (r : ℝ)) := by
              rw [← Real.rpow_add hp_pos]; congr 1; push_cast; ring
          _ ≤ (p : ℝ) ^ ((8 * (ζ_sp / α)) * (m' : ℝ) - α * (j : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1)
              have hαr_nn : 0 ≤ α * (r : ℝ) := by positivity
              have h1 : (ζ_sp + 3 * (ζ_sp / α)) * (m : ℝ) ≤ (4 * (ζ_sp / α)) * (m : ℝ) := by
                nlinarith only [hζ_lt_ζα, hm_pos]
              have h2 : (4 * (ζ_sp / α)) * (m : ℝ) ≤ (8 * (ζ_sp / α)) * (m' : ℝ) := by
                have hnn : 0 ≤ 4 * (ζ_sp / α) := by positivity
                nlinarith only [hm_le_2m', hnn]
              linarith only [h1, h2, hαr_nn]
      calc ((A₂ ∩ TruncRing.ballTR j hj b).card : ℝ)
          ≤ (p : ℝ) ^ (ζ_sp * (m : ℝ) - α * ((j + r : ℕ) : ℝ)) * (A.card : ℝ) :=
            le_trans htr_r hf
        _ ≤ (p : ℝ) ^ (ζ_sp * (m : ℝ) - α * ((j + r : ℕ) : ℝ)) *
            ((2 * (m : ℝ) * (p : ℝ) ^ r_max) * (A₂.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hA₂_lb_raw (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
        _ = ((p : ℝ) ^ (ζ_sp * (m : ℝ) - α * ((j + r : ℕ) : ℝ)) *
            (2 * (m : ℝ) * (p : ℝ) ^ r_max)) * (A₂.card : ℝ) := by ring
        _ ≤ (p : ℝ) ^ ((8 * (ζ_sp / α)) * (m' : ℝ) - α * (j : ℝ)) * (A₂.card : ℝ) :=
            mul_le_mul_of_nonneg_right hcomb (Nat.cast_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hA₂_frost : ∀ (j : ℕ) (hj : j ≤ m') (b : TruncRing (ZMod p) m'),
      ((A₂ ∩ TruncRing.ballTR j hj b).card : ℝ) ≤
        (p : ℝ) ^ (ζ_A * (m' : ℝ) - α * (j : ℝ)) * (A₂.card : ℝ) := by
    intro j hj b
    have hexp : (8 * (ζ_sp / α)) * (m' : ℝ) - α * (j : ℝ) ≤ ζ_A * (m' : ℝ) - α * (j : ℝ) := by
      have h1 : 8 * (ζ_sp / α) ≤ ζ_A := by
        have hζ_nn : 0 ≤ ζ_sp / α := by positivity
        linarith only [hparams, hδA_le_ζ, hζ_nn, hηsp_pos, hδA_pos]
      nlinarith only [h1, hm'_pos]
    exact le_trans (hA₂_frost_sharp j hj b) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp) (Nat.cast_nonneg _))
  -- Define uniform probability measure ν_C on C
  let ν_C : TruncRing (ZMod p) m' → ℝ := fun u => if u ∈ C then ((C.card : ℝ))⁻¹ else 0
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC_ne.card_pos
  have hνC_nn : ∀ u, 0 ≤ ν_C u := fun u => by dsimp only [ν_C]; split_ifs <;> positivity
  have hνC_sum : ∑ u : TruncRing (ZMod p) m', ν_C u = 1 := by
    dsimp only [ν_C]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun u : TruncRing (ZMod p) m' => u ∈ C) = C := by ext u; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hC_pos)]
  have hνC_unit : ∀ u, ¬IsUnit u → ν_C u = 0 := fun u hnu => by
    dsimp only [ν_C]
    split_ifs with hu
    · exact (hnu (hC_unit u hu)).elim
    · rfl
  have h2_le_p : (2 : ℝ) ≤ (p : ℝ) ^ ((2 * (ζ_sp / α)) * (m' : ℝ)) := by
    have h1 : (2 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith only [this]
    have h2 : (ζ_sp / α) * (m : ℝ) ≤ (2 * (ζ_sp / α)) * (m' : ℝ) := by
      have hnn : 0 ≤ ζ_sp / α := by positivity
      nlinarith only [hm_le_2m', hnn]
    exact le_trans h1 (le_trans h2m_le (Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) h2))
  have hνC_frost : ∀ (j : ℕ) (hj : j ≤ m') (b : TruncRing (ZMod p) m'),
      ∑ u ∈ TruncRing.ballTR j hj b, ν_C u ≤ (p : ℝ) ^ (ζ_A * (m' : ℝ) - α * (j : ℝ)) := by
    intro j hj b
    have hsum_eq : ∑ u ∈ TruncRing.ballTR j hj b, ν_C u =
        ((C ∩ TruncRing.ballTR j hj b).card : ℝ) / (C.card : ℝ) := by
      dsimp only [ν_C]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      congr 1; congr 1; congr 1
      ext u; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hsum_eq]
    have hA₂_pos : (0 : ℝ) < (A₂.card : ℝ) := Nat.cast_pos.mpr hA₂_ne.card_pos
    have h1 : ((C ∩ TruncRing.ballTR j hj b).card : ℝ) / (C.card : ℝ) ≤
        (2 * K₁) * (((A₂ ∩ TruncRing.ballTR j hj (c₁ * b)).card : ℝ) / (A₂.card : ℝ)) := by
      have hstep1 := div_le_div₀ (Nat.cast_nonneg _) (hC_ball j hj b) (by positivity : 0 < (A₂.card : ℝ) / (2 * K₁)) hC_card
      have hrw : ((A₂ ∩ TruncRing.ballTR j hj (c₁ * b)).card : ℝ) / ((A₂.card : ℝ) / (2 * K₁)) =
          (2 * K₁) * (((A₂ ∩ TruncRing.ballTR j hj (c₁ * b)).card : ℝ) / (A₂.card : ℝ)) := by
        field_simp [ne_of_gt hA₂_pos, ne_of_gt (lt_of_lt_of_le zero_lt_one hK₁_ge1)]
      linarith only [hstep1, hrw]
    have h2 : ((A₂ ∩ TruncRing.ballTR j hj (c₁ * b)).card : ℝ) / (A₂.card : ℝ) ≤
        (p : ℝ) ^ ((8 * (ζ_sp / α)) * (m' : ℝ) - α * (j : ℝ)) :=
      (div_le_iff₀ hA₂_pos).mpr (hA₂_frost_sharp j hj (c₁ * b))
    have h3 : 2 * K₁ * (p : ℝ) ^ ((8 * (ζ_sp / α)) * (m' : ℝ) - α * (j : ℝ)) ≤
        (p : ℝ) ^ (ζ_A * (m' : ℝ) - α * (j : ℝ)) := by
      calc 2 * K₁ * (p : ℝ) ^ ((8 * (ζ_sp / α)) * (m' : ℝ) - α * (j : ℝ))
          ≤ (p : ℝ) ^ ((2 * (ζ_sp / α)) * (m' : ℝ)) *
            (p : ℝ) ^ ((8 * (ζ_sp / α) + 2 * η_sp) * (m' : ℝ)) *
            (p : ℝ) ^ ((8 * (ζ_sp / α)) * (m' : ℝ) - α * (j : ℝ)) := by
            have hm1 := mul_le_mul h2_le_p hK₁_ub (by positivity) (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
            exact mul_le_mul_of_nonneg_right hm1 (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
        _ = (p : ℝ) ^ ((18 * (ζ_sp / α) + 2 * η_sp) * (m' : ℝ) - α * (j : ℝ)) := by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
        _ ≤ (p : ℝ) ^ (ζ_A * (m' : ℝ) - α * (j : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1)
            have hcoeff : 18 * (ζ_sp / α) + 2 * η_sp ≤ ζ_A := by
              have hζ_nn : 0 ≤ ζ_sp / α := by positivity
              linarith only [hparams, hδA_le_ζ, hζ_nn, hηsp_pos, hδA_pos]
            nlinarith only [hcoeff, hm'_pos]
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h3)
  -- Step 4: Contradiction against unconditional_single_scale_energy_sets
  have htail := (hsets m' hm'_ge_mA α hα0 (le_of_lt hα_lt_α₀) A₂ A₂ hA₂_ne hA₂_ne
    hA₂_card_ub hA₂_frost ν_C hνC_nn hνC_sum hνC_unit hνC_frost).1
  have hall_bad : ∀ u ∈ C,
      (p : ℝ) ^ (-η_A * (m' : ℝ)) * (A₂.card : ℝ) * (A₂.card : ℝ) ^ 2 <
        (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) := by
    intro u hu
    have hA₂_pos : (0 : ℝ) < (A₂.card : ℝ) := Nat.cast_pos.mpr hA₂_ne.card_pos
    have hAu_card : (A₂.image (u * ·)).card = A₂.card :=
      Finset.card_image_of_injective A₂ (mulLeft_injective_of_isUnit (hC_unit u hu))
    have hcs := card_pow_four_le_card_add_mul_energy A₂ (A₂.image (u * ·))
    rw [hAu_card] at hcs
    have hsum_le := hC_sumset u hu
    have h2K4_lt : 2 * K₁ ^ 4 < (p : ℝ) ^ (η_A * (m' : ℝ)) := by
      have hK4 : K₁ ^ 4 ≤ (p : ℝ) ^ ((32 * (ζ_sp / α) + 8 * η_sp) * (m' : ℝ)) := by
        calc K₁ ^ 4
            ≤ ((p : ℝ) ^ ((8 * (ζ_sp / α) + 2 * η_sp) * (m' : ℝ))) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hK₁_ub 4
          _ = (p : ℝ) ^ ((32 * (ζ_sp / α) + 8 * η_sp) * (m' : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; push_cast; ring
      calc 2 * K₁ ^ 4
          ≤ (p : ℝ) ^ ((2 * (ζ_sp / α)) * (m' : ℝ)) *
            (p : ℝ) ^ ((32 * (ζ_sp / α) + 8 * η_sp) * (m' : ℝ)) :=
            mul_le_mul h2_le_p hK4 (by positivity) (le_of_lt (Real.rpow_pos_of_pos hp_pos _))
        _ = (p : ℝ) ^ ((34 * (ζ_sp / α) + 8 * η_sp) * (m' : ℝ)) := by
            rw [← Real.rpow_add hp_pos]; congr 1; ring
        _ < (p : ℝ) ^ (η_A * (m' : ℝ)) := by
            apply Real.rpow_lt_rpow_of_exponent_lt hp_gt1
            have hcoeff : 34 * (ζ_sp / α) + 8 * η_sp < η_A := by
              have hζ_nn : 0 ≤ ζ_sp / α := by positivity
              linarith only [hparams, hδA_le_η, hζ_nn, hηsp_pos, hδA_pos]
            nlinarith only [hcoeff, hm'_pos]
    have h1 : (A₂.card : ℝ) ^ 4 <
        (p : ℝ) ^ (η_A * (m' : ℝ)) * (A₂.card : ℝ) * (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) := by
      have hE_pos : (0 : ℝ) < (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) := by
        by_contra hle
        push Not at hle
        have h0 : (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) = 0 :=
          le_antisymm hle (Nat.cast_nonneg _)
        rw [h0, mul_zero] at hcs
        have hpos4 : (0 : ℝ) < (A₂.card : ℝ) ^ 2 * (A₂.card : ℝ) ^ 2 := by positivity
        linarith only [hcs, hpos4]
      have h4eq : (A₂.card : ℝ) ^ 4 = (A₂.card : ℝ) ^ 2 * (A₂.card : ℝ) ^ 2 := by ring
      rw [h4eq]
      calc (A₂.card : ℝ) ^ 2 * (A₂.card : ℝ) ^ 2
          ≤ ((A₂ + A₂.image (u * ·)).card : ℝ) * (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) := hcs
        _ ≤ (2 * K₁ ^ 4 * (A₂.card : ℝ)) * (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) :=
            mul_le_mul_of_nonneg_right hsum_le (le_of_lt hE_pos)
        _ < ((p : ℝ) ^ (η_A * (m' : ℝ)) * (A₂.card : ℝ)) *
            (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2K4_lt hA₂_pos) hE_pos
    have hmul := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hp_pos (-η_A * (m' : ℝ)))
    have hL : (p : ℝ) ^ (-η_A * (m' : ℝ)) * (A₂.card : ℝ) ^ 4 =
        ((p : ℝ) ^ (-η_A * (m' : ℝ)) * (A₂.card : ℝ) * (A₂.card : ℝ) ^ 2) * (A₂.card : ℝ) := by ring
    have hR : (p : ℝ) ^ (-η_A * (m' : ℝ)) *
        ((p : ℝ) ^ (η_A * (m' : ℝ)) * (A₂.card : ℝ) * (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ)) =
        (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) * (A₂.card : ℝ) := by
      have hcancel : (p : ℝ) ^ (-η_A * (m' : ℝ)) * (p : ℝ) ^ (η_A * (m' : ℝ)) = 1 := by
        rw [← Real.rpow_add hp_pos]
        simp only [neg_mul, neg_add_cancel, Real.rpow_zero]
      calc (p : ℝ) ^ (-η_A * (m' : ℝ)) *
            ((p : ℝ) ^ (η_A * (m' : ℝ)) * (A₂.card : ℝ) * (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ))
          = ((p : ℝ) ^ (-η_A * (m' : ℝ)) * (p : ℝ) ^ (η_A * (m' : ℝ))) *
            (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) * (A₂.card : ℝ) := by ring
        _ = (additiveEnergy A₂ (A₂.image (u * ·)) : ℝ) * (A₂.card : ℝ) := by rw [hcancel, one_mul]
    rw [hL, hR] at hmul
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hA₂_pos)
  have hsum_bad_eq1 :
      ∑ c ∈ Finset.univ.filter (fun c =>
          (p : ℝ) ^ (-η_A * (m' : ℝ)) * (A₂.card : ℝ) * (A₂.card : ℝ) ^ 2 <
            (additiveEnergy A₂ (A₂.image (c * ·)) : ℝ)), ν_C c = 1 := by
    rw [← hνC_sum]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu_not
    dsimp only [ν_C]
    split_ifs with huC
    · exact (hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_bad u huC⟩)).elim
    · rfl
  rw [hsum_bad_eq1] at htail
  have hlt1 : (p : ℝ) ^ (-κ_A * (m' : ℝ)) < 1 := by
    calc (p : ℝ) ^ (-κ_A * (m' : ℝ))
        < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (by nlinarith only [hκA_pos, hm'_pos])
      _ = 1 := Real.rpow_zero _
  linarith only [htail, hlt1]

end ValuationDoublingAndSumProduct

end CharpKneserGMT.UnconditionalL2AndBridges
