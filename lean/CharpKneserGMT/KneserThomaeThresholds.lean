import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace CharpKneserGMT.KneserThomaeThresholds

/-!
# Kneser-Thomae Thresholds, Exact `Z_T` Locus, and Algebraic Sharpness Identities

This module formalizes the threshold functions `alphaKneser`, `gammaCrit`, and `tauThomae`,
their exact analytic and arithmetic properties, the exact locus `inZT`, the diagonal Thomae
law, the global Kaufman-Falconer gap `1/2`, and the algebraic sharpness and projective
identities used throughout `CharpKneserGMT`.
-/

/-! ## Section 1: Definitions and Basic Bounds -/

/-- The `D`-th Kneser-Mann quotient `(⌈β D⌉ + ⌈γ D⌉ - 1) / D`. -/
noncomputable def kneserTerm (β γ : ℝ) (D : ℕ) : ℝ :=
  ((⌈β * (D : ℝ)⌉ : ℝ) + (⌈γ * (D : ℝ)⌉ : ℝ) - 1) / (D : ℝ)

/-- The Kneser threshold `α_Kneser(β, γ) = inf_{D ≥ 2} (⌈β D⌉ + ⌈γ D⌉ - 1) / D`. -/
noncomputable def alphaKneser (β γ : ℝ) : ℝ :=
  sInf { y : ℝ | ∃ D : ℕ, 2 ≤ D ∧ y = kneserTerm β γ D }

/-- The `D`-th dual threshold quotient `(⌊α D⌋ + 1 - ⌈β D⌉) / D`. -/
noncomputable def gammaTerm (α β : ℝ) (D : ℕ) : ℝ :=
  ((⌊α * (D : ℝ)⌋ : ℝ) + 1 - (⌈β * (D : ℝ)⌉ : ℝ)) / (D : ℝ)

/-- The critical threshold `γ_crit(α, β) = sup ({0} ∪ {(⌊α D⌋ + 1 - ⌈β D⌉) / D : D ≥ 2})`. -/
noncomputable def gammaCrit (α β : ℝ) : ℝ :=
  sSup ({(0 : ℝ)} ∪ { y : ℝ | ∃ D : ℕ, 2 ≤ D ∧ y = gammaTerm α β D })

/-- The diagonal Thomae threshold `τ_Thomae(s) = γ_crit(s / 2, s / 2)`. -/
noncomputable def tauThomae (s : ℝ) : ℝ :=
  gammaCrit (s / 2) (s / 2)

/-- The exceptional locus `Z_T` where `γ_crit(α, β) = min(α, 1 - β)`. -/
def inZT (α β : ℝ) : Prop :=
  (∃ p0 q0 : ℕ, 2 ≤ q0 ∧ 1 ≤ p0 ∧ p0 < q0 ∧ Nat.Coprime p0 q0 ∧
    α = (p0 : ℝ) / (q0 : ℝ) ∧ β ≤ 1 / (q0 : ℝ)) ∨
  (∃ r0 s0 : ℕ, 2 ≤ s0 ∧ 1 ≤ r0 ∧ r0 < s0 ∧ Nat.Coprime r0 s0 ∧
    β = (r0 : ℝ) / (s0 : ℝ) ∧ 1 - 1 / (s0 : ℝ) ≤ α)

lemma kneserSet_nonempty (β γ : ℝ) :
    { y : ℝ | ∃ D : ℕ, 2 ≤ D ∧ y = kneserTerm β γ D }.Nonempty :=
  ⟨kneserTerm β γ 2, 2, le_rfl, rfl⟩

lemma kneserTerm_ge_max {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {D : ℕ} (hD : 2 ≤ D) :
    max β γ ≤ kneserTerm β γ D := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hβD : 0 < β * (D : ℝ) := mul_pos hβ hDpos
  have hγD : 0 < γ * (D : ℝ) := mul_pos hγ hDpos
  have hceilβ_one : (1 : ℝ) ≤ (⌈β * (D : ℝ)⌉ : ℝ) := by
    exact_mod_cast (Int.one_le_ceil_iff.mpr hβD)
  have hceilγ_one : (1 : ℝ) ≤ (⌈γ * (D : ℝ)⌉ : ℝ) := by
    exact_mod_cast (Int.one_le_ceil_iff.mpr hγD)
  have hceilβ : β * (D : ℝ) ≤ (⌈β * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
  have hceilγ : γ * (D : ℝ) ≤ (⌈γ * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
  rw [max_le_iff]
  constructor
  · rw [kneserTerm, le_div_iff₀ hDpos]
    linarith
  · rw [kneserTerm, le_div_iff₀ hDpos]
    linarith

lemma kneserSet_bddBelow {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    BddBelow { y : ℝ | ∃ D : ℕ, 2 ≤ D ∧ y = kneserTerm β γ D } := by
  refine ⟨max β γ, ?_⟩
  rintro y ⟨D, hD, rfl⟩
  exact kneserTerm_ge_max hβ hγ hD

lemma alphaKneser_le_term {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {D : ℕ} (hD : 2 ≤ D) :
    alphaKneser β γ ≤ kneserTerm β γ D :=
  csInf_le (kneserSet_bddBelow hβ hγ) ⟨D, hD, rfl⟩

theorem alphaKneser_ge_max {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    max β γ ≤ alphaKneser β γ := by
  refine le_csInf (kneserSet_nonempty β γ) ?_
  rintro y ⟨D, hD, rfl⟩
  exact kneserTerm_ge_max hβ hγ hD

lemma kneserTerm_lt_add_inv {β γ : ℝ} {D : ℕ} (hD : 2 ≤ D) :
    kneserTerm β γ D < β + γ + 1 / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have h1 : (⌈β * (D : ℝ)⌉ : ℝ) < β * (D : ℝ) + 1 := Int.ceil_lt_add_one _
  have h2 : (⌈γ * (D : ℝ)⌉ : ℝ) < γ * (D : ℝ) + 1 := Int.ceil_lt_add_one _
  rw [kneserTerm]
  have hnum : (⌈β * (D : ℝ)⌉ : ℝ) + (⌈γ * (D : ℝ)⌉ : ℝ) - 1 <
      (β + γ) * (D : ℝ) + 1 := by linarith
  calc
    ((⌈β * (D : ℝ)⌉ : ℝ) + (⌈γ * (D : ℝ)⌉ : ℝ) - 1) / (D : ℝ)
        < ((β + γ) * (D : ℝ) + 1) / (D : ℝ) := div_lt_div_of_pos_right hnum hDpos
    _ = β + γ + 1 / (D : ℝ) := by field_simp

theorem alphaKneser_le_add {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    alphaKneser β γ ≤ β + γ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let D : ℕ := max 2 N
  have hD2 : 2 ≤ D := le_max_left 2 N
  have hDN : (N : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right 2 N
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hinv : 1 / (D : ℝ) ≤ ε := by
    have h1 : 1 / ε < (D : ℝ) := lt_of_lt_of_le hN hDN
    rw [div_le_iff₀ hDpos]
    have h2 : 1 < ε * (D : ℝ) := by
      rwa [div_lt_iff₀ hε, mul_comm] at h1
    linarith
  have hle : alphaKneser β γ ≤ kneserTerm β γ D := alphaKneser_le_term hβ hγ hD2
  have hlt : kneserTerm β γ D < β + γ + 1 / (D : ℝ) := kneserTerm_lt_add_inv hD2
  linarith

lemma gammaTerm_le_min {α β : ℝ} (hα1 : α < 1) (hβ0 : 0 < β) {D : ℕ} (hD : 2 ≤ D) :
    gammaTerm α β D ≤ min α (1 - β) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hβD : 0 < β * (D : ℝ) := mul_pos hβ0 hDpos
  have hceilβ_one : (1 : ℝ) ≤ (⌈β * (D : ℝ)⌉ : ℝ) := by
    exact_mod_cast (Int.one_le_ceil_iff.mpr hβD)
  have hceilβ : β * (D : ℝ) ≤ (⌈β * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
  have hfloorα : (⌊α * (D : ℝ)⌋ : ℝ) ≤ α * (D : ℝ) := Int.floor_le _
  have hfloorα_lt : (⌊α * (D : ℝ)⌋ : ℤ) < (D : ℤ) := by
    rw [Int.floor_lt]
    have : α * (D : ℝ) < 1 * (D : ℝ) := mul_lt_mul_of_pos_right hα1 hDpos
    simpa using this
  have hfloorα_le : (⌊α * (D : ℝ)⌋ : ℝ) ≤ (D : ℝ) - 1 := by
    have hZ : (⌊α * (D : ℝ)⌋ : ℤ) ≤ (D : ℤ) - 1 := by omega
    exact_mod_cast hZ
  rw [le_min_iff]
  constructor
  · rw [gammaTerm, div_le_iff₀ hDpos]
    linarith
  · rw [gammaTerm, div_le_iff₀ hDpos]
    linarith

lemma gammaSet_nonempty (α β : ℝ) :
    ({(0 : ℝ)} ∪ { y : ℝ | ∃ D : ℕ, 2 ≤ D ∧ y = gammaTerm α β D }).Nonempty :=
  ⟨0, Or.inl rfl⟩

lemma gammaSet_bddAbove {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    BddAbove ({(0 : ℝ)} ∪ { y : ℝ | ∃ D : ℕ, 2 ≤ D ∧ y = gammaTerm α β D }) := by
  refine ⟨min α (1 - β), ?_⟩
  rintro y (rfl | ⟨D, hD, rfl⟩)
  · exact le_min hα0.le (sub_nonneg.mpr hβ1)
  · exact gammaTerm_le_min hα1 hβ0 hD

lemma zero_le_gammaCrit {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    0 ≤ gammaCrit α β :=
  le_csSup (gammaSet_bddAbove hα0 hα1 hβ0 hβ1) (Or.inl rfl)

lemma gammaTerm_le_gammaCrit {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {D : ℕ} (hD : 2 ≤ D) :
    gammaTerm α β D ≤ gammaCrit α β :=
  le_csSup (gammaSet_bddAbove hα0 hα1 hβ0 hβ1) (Or.inr ⟨D, hD, rfl⟩)

lemma gammaCrit_le_min_of_le_one {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    gammaCrit α β ≤ min α (1 - β) := by
  refine csSup_le (gammaSet_nonempty α β) ?_
  rintro y (rfl | ⟨D, hD, rfl⟩)
  · exact le_min hα0.le (sub_nonneg.mpr hβ1)
  · exact gammaTerm_le_min hα1 hβ0 hD

theorem gammaCrit_le_min_kaufman_falconer {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    gammaCrit α β ≤ min α (1 - β) :=
  gammaCrit_le_min_of_le_one hα0 hα1 hβ0 hβ1.le

/-! ## Section 2: Left-Continuity, Dual Infimum Identity, and Diagonal Non-Unit-Fraction Criterion -/

private lemma exists_pos_le_on_Ico (D₀ : ℕ) (f : ℕ → ℝ)
    (hf : ∀ D, 2 ≤ D → D < D₀ → 0 < f D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D, 2 ≤ D → D < D₀ → δ ≤ f D := by
  induction D₀ with
  | zero => exact ⟨1, one_pos, fun D _ h => by omega⟩
  | succ n ih =>
    obtain ⟨δ, hδpos, hδ⟩ := ih (fun D h2 hlt => hf D h2 (Nat.lt_succ_of_lt hlt))
    by_cases hn : 2 ≤ n
    · refine ⟨min δ (f n), lt_min hδpos (hf n hn (Nat.lt_succ_self n)), fun D h2 hlt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · exact (min_le_left _ _).trans (hδ D h2 h)
      · exact min_le_right _ _
    · refine ⟨δ, hδpos, fun D h2 hlt => ?_⟩
      have hDn : D < n := by omega
      exact hδ D h2 hDn

private lemma exists_lt_on_Ico (D₀ : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ D, 2 ≤ D → D < D₀ → f D < B) :
    ∃ M : ℝ, M < B ∧ ∀ D, 2 ≤ D → D < D₀ → f D ≤ M := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_le_on_Ico D₀ (fun D => B - f D)
    (fun D h2 hlt => sub_pos.mpr (hf D h2 hlt))
  refine ⟨B - δ, by linarith, fun D h2 hlt => ?_⟩
  have := hδ D h2 hlt
  linarith

private lemma ceil_sub_eq_of_lt {x r : ℝ} (hr0 : 0 ≤ r) (hr : r < x - ((⌈x⌉ : ℝ) - 1)) :
    ⌈x - r⌉ = ⌈x⌉ := by
  rw [Int.ceil_eq_iff]
  exact ⟨by linarith, by linarith [Int.le_ceil x]⟩

theorem alphaKneser_left_continuous {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hα : α < min 1 (alphaKneser β γ)) :
    ∃ ρ > 0, ρ < β ∧ ρ < γ ∧
      α + (min 1 (alphaKneser β γ) - α) / 2 ≤ min 1 (alphaKneser (β - ρ) (γ - ρ)) := by
  set M := min 1 (alphaKneser β γ) with hM_def
  set δ := (M - α) / 2 with hδ_def
  have hδpos : 0 < δ := by linarith
  have hM1 : M ≤ 1 := min_le_left _ _
  have hMkn : M ≤ alphaKneser β γ := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  let D₁ : ℕ := max 2 N
  let gap : ℕ → ℝ := fun D =>
    min ((β * (D : ℝ) - ((⌈β * (D : ℝ)⌉ : ℝ) - 1)) / (D : ℝ))
        ((γ * (D : ℝ) - ((⌈γ * (D : ℝ)⌉ : ℝ) - 1)) / (D : ℝ))
  have hgap_pos : ∀ D, 2 ≤ D → D < D₁ → 0 < gap D := by
    intro D hD _
    have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
    have h1 : (⌈β * (D : ℝ)⌉ : ℝ) - 1 < β * (D : ℝ) := (Int.ceil_eq_iff.mp rfl).1
    have h2 : (⌈γ * (D : ℝ)⌉ : ℝ) - 1 < γ * (D : ℝ) := (Int.ceil_eq_iff.mp rfl).1
    exact lt_min (div_pos (by linarith) hDpos) (div_pos (by linarith) hDpos)
  obtain ⟨ρ₀, hρ₀pos, hρ₀⟩ := exists_pos_le_on_Ico D₁ gap hgap_pos
  let ρ : ℝ := min (min (β / 2) (γ / 2)) (min (δ / 4) (ρ₀ / 2))
  have hρpos : 0 < ρ := by
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  have hρβ : ρ < β := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hργ : ρ < γ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hρδ : ρ ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρρ₀ : ρ < ρ₀ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  refine ⟨ρ, hρpos, hρβ, hργ, le_min (by linarith) ?_⟩
  refine le_csInf (kneserSet_nonempty (β - ρ) (γ - ρ)) ?_
  rintro y ⟨D, hD2, rfl⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  by_cases hDlt : D < D₁
  · have hρgap : ρ < gap D := lt_of_lt_of_le hρρ₀ (hρ₀ D hD2 hDlt)
    have hρ1 : ρ * (D : ℝ) < β * (D : ℝ) - ((⌈β * (D : ℝ)⌉ : ℝ) - 1) := by
      have := (lt_min_iff.mp hρgap).1
      rwa [lt_div_iff₀ hDpos] at this
    have hρ2 : ρ * (D : ℝ) < γ * (D : ℝ) - ((⌈γ * (D : ℝ)⌉ : ℝ) - 1) := by
      have := (lt_min_iff.mp hρgap).2
      rwa [lt_div_iff₀ hDpos] at this
    have hβeq : ⌈(β - ρ) * (D : ℝ)⌉ = ⌈β * (D : ℝ)⌉ := by
      rw [sub_mul]
      exact ceil_sub_eq_of_lt (by positivity) hρ1
    have hγeq : ⌈(γ - ρ) * (D : ℝ)⌉ = ⌈γ * (D : ℝ)⌉ := by
      rw [sub_mul]
      exact ceil_sub_eq_of_lt (by positivity) hρ2
    have hterm : kneserTerm (β - ρ) (γ - ρ) D = kneserTerm β γ D := by
      simp only [kneserTerm, hβeq, hγeq]
    rw [hterm]
    have hle : alphaKneser β γ ≤ kneserTerm β γ D := alphaKneser_le_term hβ hγ hD2
    linarith
  · have hND : (N : ℝ) ≤ (D : ℝ) := by
      have : N ≤ D := le_trans (le_max_right 2 N) (Nat.le_of_not_lt hDlt)
      exact_mod_cast this
    have hinv : 1 / (D : ℝ) ≤ δ / 2 := by
      have h1 : 2 / δ < (D : ℝ) := lt_of_lt_of_le hN hND
      have h2 : 2 < δ * (D : ℝ) := by rwa [div_lt_iff₀ hδpos, mul_comm] at h1
      rw [div_le_iff₀ hDpos]
      linarith
    have hkn : M ≤ β + γ := hMkn.trans (alphaKneser_le_add hβ hγ)
    have hlb : β + γ - 2 * ρ - 1 / (D : ℝ) ≤ kneserTerm (β - ρ) (γ - ρ) D := by
      have hc1 : (β - ρ) * (D : ℝ) ≤ (⌈(β - ρ) * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
      have hc2 : (γ - ρ) * (D : ℝ) ≤ (⌈(γ - ρ) * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
      rw [kneserTerm]
      have hnum : (β + γ - 2 * ρ) * (D : ℝ) - 1 ≤
          (⌈(β - ρ) * (D : ℝ)⌉ : ℝ) + (⌈(γ - ρ) * (D : ℝ)⌉ : ℝ) - 1 := by linarith
      calc
        β + γ - 2 * ρ - 1 / (D : ℝ)
            = ((β + γ - 2 * ρ) * (D : ℝ) - 1) / (D : ℝ) := by field_simp
        _ ≤ ((⌈(β - ρ) * (D : ℝ)⌉ : ℝ) + (⌈(γ - ρ) * (D : ℝ)⌉ : ℝ) - 1) / (D : ℝ) :=
            div_le_div_of_nonneg_right hnum hDpos.le
    linarith

lemma lt_kneserTerm_iff_gammaTerm_lt {α β γ : ℝ} {D : ℕ} (hD : 2 ≤ D) :
    α < kneserTerm β γ D ↔ gammaTerm α β D < γ := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  rw [kneserTerm, gammaTerm, lt_div_iff₀ hDpos, div_lt_iff₀ hDpos]
  have h1 : α * (D : ℝ) < (⌈β * (D : ℝ)⌉ : ℝ) + (⌈γ * (D : ℝ)⌉ : ℝ) - 1 ↔
      (⌊α * (D : ℝ)⌋ : ℤ) + 1 ≤ ⌈β * (D : ℝ)⌉ + ⌈γ * (D : ℝ)⌉ - 1 := by
    have hcast : ((⌈β * (D : ℝ)⌉ + ⌈γ * (D : ℝ)⌉ - 1 : ℤ) : ℝ) =
        (⌈β * (D : ℝ)⌉ : ℝ) + (⌈γ * (D : ℝ)⌉ : ℝ) - 1 := by push_cast; ring
    rw [← hcast, ← Int.floor_lt]
    omega
  have h2 : (⌊α * (D : ℝ)⌋ : ℤ) + 1 ≤ ⌈β * (D : ℝ)⌉ + ⌈γ * (D : ℝ)⌉ - 1 ↔
      (⌊α * (D : ℝ)⌋ : ℤ) + 1 - ⌈β * (D : ℝ)⌉ < ⌈γ * (D : ℝ)⌉ := by omega
  have h3 : (⌊α * (D : ℝ)⌋ : ℤ) + 1 - ⌈β * (D : ℝ)⌉ < ⌈γ * (D : ℝ)⌉ ↔
      ((⌊α * (D : ℝ)⌋ : ℝ) + 1 - (⌈β * (D : ℝ)⌉ : ℝ)) < γ * (D : ℝ) := by
    have hcast : ((⌊α * (D : ℝ)⌋ + 1 - ⌈β * (D : ℝ)⌉ : ℤ) : ℝ) =
        (⌊α * (D : ℝ)⌋ : ℝ) + 1 - (⌈β * (D : ℝ)⌉ : ℝ) := by push_cast; ring
    rw [← hcast, ← not_le, Int.ceil_le, not_le]
  exact h1.trans (h2.trans h3)

lemma alpha_sub_beta_le_gammaCrit {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    α - β ≤ gammaCrit α β := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let D : ℕ := max 2 N
  have hD2 : 2 ≤ D := le_max_left 2 N
  have hDN : (N : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right 2 N
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hinv : 1 / (D : ℝ) ≤ ε := by
    have h1 : 1 / ε < (D : ℝ) := lt_of_lt_of_le hN hDN
    have h2 : 1 < ε * (D : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at h1
    rw [div_le_iff₀ hDpos]
    linarith
  have hf : α * (D : ℝ) - 1 < (⌊α * (D : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
  have hc : (⌈β * (D : ℝ)⌉ : ℝ) < β * (D : ℝ) + 1 := Int.ceil_lt_add_one _
  have hterm : α - β - 1 / (D : ℝ) < gammaTerm α β D := by
    rw [gammaTerm]
    have hnum : (α - β) * (D : ℝ) - 1 <
        (⌊α * (D : ℝ)⌋ : ℝ) + 1 - (⌈β * (D : ℝ)⌉ : ℝ) := by linarith
    calc
      α - β - 1 / (D : ℝ)
          = ((α - β) * (D : ℝ) - 1) / (D : ℝ) := by field_simp
      _ < ((⌊α * (D : ℝ)⌋ : ℝ) + 1 - (⌈β * (D : ℝ)⌉ : ℝ)) / (D : ℝ) :=
          div_lt_div_of_pos_right hnum hDpos
  have hle : gammaTerm α β D ≤ gammaCrit α β :=
    gammaTerm_le_gammaCrit hα0 hα1 hβ0 hβ1 hD2
  linarith

lemma alpha_lt_alphaKneser_of_gammaCrit_lt {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hγ : gammaCrit α β < γ) :
    α < alphaKneser β γ := by
  have hη : 0 < β + γ - α := by
    have := alpha_sub_beta_le_gammaCrit hα0 hα1 hβ0 hβ1
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (β + γ - α))
  let D₁ : ℕ := max 2 N
  have hpos_small : ∀ D, 2 ≤ D → D < D₁ → 0 < kneserTerm β γ D - α := by
    intro D hD2 _
    have hgt : gammaTerm α β D < γ :=
      lt_of_le_of_lt (gammaTerm_le_gammaCrit hα0 hα1 hβ0 hβ1 hD2) hγ
    have := (lt_kneserTerm_iff_gammaTerm_lt hD2).mpr hgt
    linarith
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := exists_pos_le_on_Ico D₁ (fun D => kneserTerm β γ D - α) hpos_small
  let δ : ℝ := min ((β + γ - α) / 2) δ₁
  have hδpos : 0 < δ := lt_min (by linarith) hδ₁pos
  have hle : α + δ ≤ alphaKneser β γ := by
    refine le_csInf (kneserSet_nonempty β γ) ?_
    rintro y ⟨D, hD2, rfl⟩
    have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
    by_cases hDlt : D < D₁
    · have := hδ₁ D hD2 hDlt
      have : δ ≤ δ₁ := min_le_right _ _
      linarith
    · have hND : (N : ℝ) ≤ (D : ℝ) := by
        have : N ≤ D := le_trans (le_max_right 2 N) (Nat.le_of_not_lt hDlt)
        exact_mod_cast this
      have hinv : 1 / (D : ℝ) ≤ (β + γ - α) / 2 := by
        have h1 : 2 / (β + γ - α) < (D : ℝ) := lt_of_lt_of_le hN hND
        have h2 : 2 < (β + γ - α) * (D : ℝ) := by rwa [div_lt_iff₀ hη, mul_comm] at h1
        rw [div_le_iff₀ hDpos]
        linarith
      have hlb : β + γ - 1 / (D : ℝ) ≤ kneserTerm β γ D := by
        have hc1 : β * (D : ℝ) ≤ (⌈β * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
        have hc2 : γ * (D : ℝ) ≤ (⌈γ * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
        rw [kneserTerm]
        have hnum : (β + γ) * (D : ℝ) - 1 ≤
            (⌈β * (D : ℝ)⌉ : ℝ) + (⌈γ * (D : ℝ)⌉ : ℝ) - 1 := by linarith
        calc
          β + γ - 1 / (D : ℝ)
              = ((β + γ) * (D : ℝ) - 1) / (D : ℝ) := by field_simp
          _ ≤ ((⌈β * (D : ℝ)⌉ : ℝ) + (⌈γ * (D : ℝ)⌉ : ℝ) - 1) / (D : ℝ) :=
              div_le_div_of_nonneg_right hnum hDpos.le
      have : δ ≤ (β + γ - α) / 2 := min_le_left _ _
      linarith
  linarith

theorem gammaCrit_eq_inf_threshold {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    gammaCrit α β = sInf { γ : ℝ | 0 < γ ∧ γ ≤ 1 ∧ α < alphaKneser β γ } := by
  set S : Set ℝ := { γ : ℝ | 0 < γ ∧ γ ≤ 1 ∧ α < alphaKneser β γ }
  have h1S : (1 : ℝ) ∈ S := by
    refine ⟨one_pos, le_rfl, ?_⟩
    have hmax : max β 1 ≤ alphaKneser β 1 := alphaKneser_ge_max hβ0 one_pos
    have : (1 : ℝ) ≤ max β 1 := le_max_right β 1
    linarith
  have hSne : S.Nonempty := ⟨1, h1S⟩
  have hSbdd : BddBelow S := ⟨0, fun _ h => h.1.le⟩
  apply le_antisymm
  · refine le_csInf hSne ?_
    rintro γ ⟨hγ0, _, hαlt⟩
    refine csSup_le (gammaSet_nonempty α β) ?_
    rintro y (rfl | ⟨D, hD2, rfl⟩)
    · exact hγ0.le
    · have hlt : α < kneserTerm β γ D :=
        lt_of_lt_of_le hαlt (alphaKneser_le_term hβ0 hγ0 hD2)
      exact ((lt_kneserTerm_iff_gammaTerm_lt hD2).mp hlt).le
  · have hG1 : gammaCrit α β < 1 :=
      lt_of_le_of_lt ((gammaCrit_le_min_of_le_one hα0 hα1 hβ0 hβ1).trans (min_le_left _ _)) hα1
    have hG0 : 0 ≤ gammaCrit α β := zero_le_gammaCrit hα0 hα1 hβ0 hβ1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let ε' : ℝ := min ε (1 - gammaCrit α β)
    have hε'pos : 0 < ε' := lt_min hε (by linarith)
    have hmem : gammaCrit α β + ε' ∈ S := by
      refine ⟨by linarith, by linarith [min_le_right ε (1 - gammaCrit α β)], ?_⟩
      exact alpha_lt_alphaKneser_of_gammaCrit_lt hα0 hα1 hβ0 hβ1 (by linarith)
    have hle : sInf S ≤ gammaCrit α β + ε' := csInf_le hSbdd hmem
    linarith [min_le_left ε (1 - gammaCrit α β)]

theorem gammaCrit_eq_closed_form {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    sInf { γ : ℝ | 0 < γ ∧ γ ≤ 1 ∧ α < alphaKneser β γ } =
      sSup ({(0 : ℝ)} ∪ { y : ℝ | ∃ D : ℕ, 2 ≤ D ∧ y = gammaTerm α β D }) :=
  (gammaCrit_eq_inf_threshold hα0 hα1 hβ0 hβ1).symm

theorem alphaKneser_diag_gt_iff_not_unit_frac {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    α < alphaKneser α α ↔ ∀ D : ℕ, 2 ≤ D → α ≠ 1 / (D : ℝ) := by
  constructor
  · intro hlt D hD2 heq
    have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
    have hmul : α * (D : ℝ) = 1 := by rw [heq]; field_simp
    have hceil : (⌈α * (D : ℝ)⌉ : ℝ) = 1 := by rw [hmul]; simp
    have hterm : kneserTerm α α D = α := by
      rw [kneserTerm, hceil, heq]; ring
    have hle : alphaKneser α α ≤ kneserTerm α α D := alphaKneser_le_term hα0 hα0 hD2
    linarith
  · intro hne
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / α)
    let D₁ : ℕ := max 2 N
    have hpos_small : ∀ D, 2 ≤ D → D < D₁ → 0 < kneserTerm α α D - α := by
      intro D hD2 _
      have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
      have hαD : 0 < α * (D : ℝ) := mul_pos hα0 hDpos
      have hceil1 : (1 : ℤ) ≤ ⌈α * (D : ℝ)⌉ := Int.one_le_ceil_iff.mpr hαD
      rw [sub_pos, kneserTerm, lt_div_iff₀ hDpos]
      rcases eq_or_lt_of_le hceil1 with h1 | h2
      · have h1r : (⌈α * (D : ℝ)⌉ : ℝ) = 1 := by exact_mod_cast h1.symm
        have hle1 : α * (D : ℝ) ≤ 1 := by
          have := Int.le_ceil (α * (D : ℝ))
          linarith
        have hlt1 : α * (D : ℝ) < 1 := by
          refine lt_of_le_of_ne hle1 fun heq => hne D hD2 ?_
          rw [eq_div_iff hDpos.ne']
          exact heq
        linarith
      · have h2r : (2 : ℝ) ≤ (⌈α * (D : ℝ)⌉ : ℝ) := by
          have : (2 : ℤ) ≤ ⌈α * (D : ℝ)⌉ := by omega
          exact_mod_cast this
        have hle : α * (D : ℝ) ≤ (⌈α * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
        linarith
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := exists_pos_le_on_Ico D₁ (fun D => kneserTerm α α D - α) hpos_small
    let δ : ℝ := min (α / 2) δ₁
    have hδpos : 0 < δ := lt_min (by linarith) hδ₁pos
    have hle : α + δ ≤ alphaKneser α α := by
      refine le_csInf (kneserSet_nonempty α α) ?_
      rintro y ⟨D, hD2, rfl⟩
      have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
      by_cases hDlt : D < D₁
      · have := hδ₁ D hD2 hDlt
        have : δ ≤ δ₁ := min_le_right _ _
        linarith
      · have hND : (N : ℝ) ≤ (D : ℝ) := by
          have : N ≤ D := le_trans (le_max_right 2 N) (Nat.le_of_not_lt hDlt)
          exact_mod_cast this
        have hinv : 1 / (D : ℝ) ≤ α / 2 := by
          have h1 : 2 / α < (D : ℝ) := lt_of_lt_of_le hN hND
          have h2 : 2 < α * (D : ℝ) := by rwa [div_lt_iff₀ hα0, mul_comm] at h1
          rw [div_le_iff₀ hDpos]
          linarith
        have hlb : 2 * α - 1 / (D : ℝ) ≤ kneserTerm α α D := by
          have hc : α * (D : ℝ) ≤ (⌈α * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
          rw [kneserTerm]
          have hnum : (2 * α) * (D : ℝ) - 1 ≤
              (⌈α * (D : ℝ)⌉ : ℝ) + (⌈α * (D : ℝ)⌉ : ℝ) - 1 := by linarith
          calc
            2 * α - 1 / (D : ℝ)
                = ((2 * α) * (D : ℝ) - 1) / (D : ℝ) := by field_simp
            _ ≤ ((⌈α * (D : ℝ)⌉ : ℝ) + (⌈α * (D : ℝ)⌉ : ℝ) - 1) / (D : ℝ) :=
                div_le_div_of_nonneg_right hnum hDpos.le
        have : δ ≤ α / 2 := min_le_left _ _
        linarith
    linarith

/-! ## Section 3: Exact `Z_T` Locus, Thomae Diagonal Law, and Global Kaufman-Falconer Gap -/

private lemma reduce_rat_lt_one {p D : ℕ} (hp1 : 1 ≤ p) (hpD : p < D) :
    ∃ p0 q0 : ℕ, 2 ≤ q0 ∧ 1 ≤ p0 ∧ p0 < q0 ∧ Nat.Coprime p0 q0 ∧
      q0 ≤ D ∧ (p : ℝ) / (D : ℝ) = (p0 : ℝ) / (q0 : ℝ) := by
  let g := Nat.gcd p D
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left D (by omega)
  have hgp : g ∣ p := Nat.gcd_dvd_left p D
  have hgD : g ∣ D := Nat.gcd_dvd_right p D
  let p0 := p / g
  let q0 := D / g
  have hp_eq : g * p0 = p := Nat.mul_div_cancel' hgp
  have hD_eq : g * q0 = D := Nat.mul_div_cancel' hgD
  have hcop : Nat.Coprime p0 q0 := Nat.coprime_div_gcd_div_gcd hgpos
  have hp0_ge : 1 ≤ p0 := Nat.pos_of_ne_zero fun hp0_zero => by
    rw [hp0_zero, mul_zero] at hp_eq
    omega
  have hp0_lt : p0 < q0 := by
    have : g * p0 < g * q0 := by rw [hp_eq, hD_eq]; exact hpD
    exact Nat.lt_of_mul_lt_mul_left this
  have hq0_ge : 2 ≤ q0 := by omega
  have hq0_le : q0 ≤ D := Nat.div_le_self D g
  have hdiv : (p : ℝ) / (D : ℝ) = (p0 : ℝ) / (q0 : ℝ) := by
    have hgne : (g : ℝ) ≠ 0 := by positivity
    have hpr : (p : ℝ) = (g : ℝ) * (p0 : ℝ) := by exact_mod_cast hp_eq.symm
    have hDr : (D : ℝ) = (g : ℝ) * (q0 : ℝ) := by exact_mod_cast hD_eq.symm
    rw [hpr, hDr, mul_div_mul_left _ _ hgne]
  exact ⟨p0, q0, hq0_ge, hp0_ge, hp0_lt, hcop, hq0_le, hdiv⟩

private lemma exists_attaining_D_of_gammaCrit_eq_min {α β : ℝ}
    (hβ0 : 0 < β) (hβα : β ≤ α) (hα1 : α < 1)
    (heq : gammaCrit α β = min α (1 - β)) :
    ∃ D : ℕ, 2 ≤ D ∧ gammaTerm α β D = min α (1 - β) := by
  have hα0 : 0 < α := lt_of_lt_of_le hβ0 hβα
  set M := min α (1 - β)
  have hMpos : 0 < M := lt_min hα0 (by linarith)
  have hgap : 0 < M - (α - β) := by
    have : α - β < M := lt_min (by linarith) (by linarith)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (M - (α - β)))
  let D₁ : ℕ := max 2 N
  by_contra hno
  push Not at hno
  have hlt_all : ∀ D, 2 ≤ D → D < D₁ → gammaTerm α β D < M := fun D hD2 _ =>
    lt_of_le_of_ne (gammaTerm_le_min hα1 hβ0 hD2) (hno D hD2)
  obtain ⟨B₁, hB₁lt, hB₁⟩ := exists_lt_on_Ico D₁ (gammaTerm α β) M hlt_all
  let B : ℝ := max (max 0 B₁) (M - (M - (α - β)) / 2)
  have hBlt : B < M := max_lt (max_lt hMpos hB₁lt) (by linarith)
  have hG_le : gammaCrit α β ≤ B := by
    refine csSup_le (gammaSet_nonempty α β) ?_
    rintro y (rfl | ⟨D, hD2, rfl⟩)
    · exact le_trans (le_max_left 0 B₁) (le_max_left _ _)
    · by_cases hDlt : D < D₁
      · exact le_trans (le_trans (hB₁ D hD2 hDlt) (le_max_right 0 B₁)) (le_max_left _ _)
      · have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
        have hND : (N : ℝ) ≤ (D : ℝ) := by
          have : N ≤ D := le_trans (le_max_right 2 N) (Nat.le_of_not_lt hDlt)
          exact_mod_cast this
        have hinv : 1 / (D : ℝ) ≤ (M - (α - β)) / 2 := by
          have h1 : 2 / (M - (α - β)) < (D : ℝ) := lt_of_lt_of_le hN hND
          have h2 : 2 < (M - (α - β)) * (D : ℝ) := by
            rwa [div_lt_iff₀ hgap, mul_comm] at h1
          rw [div_le_iff₀ hDpos]
          linarith
        have hterm : gammaTerm α β D ≤ α - β + 1 / (D : ℝ) := by
          have hf : (⌊α * (D : ℝ)⌋ : ℝ) ≤ α * (D : ℝ) := Int.floor_le _
          have hc : β * (D : ℝ) ≤ (⌈β * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
          rw [gammaTerm]
          have hnum : (⌊α * (D : ℝ)⌋ : ℝ) + 1 - (⌈β * (D : ℝ)⌉ : ℝ) ≤
              (α - β) * (D : ℝ) + 1 := by linarith
          calc
            ((⌊α * (D : ℝ)⌋ : ℝ) + 1 - (⌈β * (D : ℝ)⌉ : ℝ)) / (D : ℝ)
                ≤ ((α - β) * (D : ℝ) + 1) / (D : ℝ) :=
                  div_le_div_of_nonneg_right hnum hDpos.le
            _ = α - β + 1 / (D : ℝ) := by field_simp
        have hle2 : gammaTerm α β D ≤ M - (M - (α - β)) / 2 := by linarith
        exact hle2.trans (le_max_right _ _)
  linarith

private lemma inZT_of_gammaCrit_eq_min {α β : ℝ}
    (hβ0 : 0 < β) (hβα : β ≤ α) (hα1 : α < 1)
    (heq : gammaCrit α β = min α (1 - β)) : inZT α β := by
  have hα0 : 0 < α := lt_of_lt_of_le hβ0 hβα
  have hβ1 : β < 1 := lt_of_le_of_lt hβα hα1
  obtain ⟨D, hD2, htermM⟩ := exists_attaining_D_of_gammaCrit_eq_min hβ0 hβα hα1 heq
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hceilβ_one : (1 : ℝ) ≤ (⌈β * (D : ℝ)⌉ : ℝ) := by
    exact_mod_cast (Int.one_le_ceil_iff.mpr (mul_pos hβ0 hDpos))
  have hceilβ : β * (D : ℝ) ≤ (⌈β * (D : ℝ)⌉ : ℝ) := Int.le_ceil _
  have hfloorα : (⌊α * (D : ℝ)⌋ : ℝ) ≤ α * (D : ℝ) := Int.floor_le _
  have hfloorα_lt : (⌊α * (D : ℝ)⌋ : ℤ) < (D : ℤ) := by
    rw [Int.floor_lt]
    have : α * (D : ℝ) < 1 * (D : ℝ) := mul_lt_mul_of_pos_right hα1 hDpos
    simpa using this
  have hfloorα_le : (⌊α * (D : ℝ)⌋ : ℝ) ≤ (D : ℝ) - 1 := by
    have hZ : (⌊α * (D : ℝ)⌋ : ℤ) ≤ (D : ℤ) - 1 := by omega
    exact_mod_cast hZ
  rcases le_total α (1 - β) with hmin | hmin
  · left
    have htermα : gammaTerm α β D = α := by rw [htermM]; exact min_eq_left hmin
    have hnum : (⌊α * (D : ℝ)⌋ : ℝ) + 1 - (⌈β * (D : ℝ)⌉ : ℝ) = α * (D : ℝ) := by
      rw [gammaTerm, div_eq_iff hDpos.ne'] at htermα
      exact htermα
    have hf_eq : (⌊α * (D : ℝ)⌋ : ℝ) = α * (D : ℝ) := by linarith
    have hc_eq : (⌈β * (D : ℝ)⌉ : ℝ) = 1 := by linarith
    have hfloor_pos : 0 < ⌊α * (D : ℝ)⌋ := by
      have hpos : (0 : ℝ) < (⌊α * (D : ℝ)⌋ : ℝ) := by
        rw [hf_eq]; exact mul_pos hα0 hDpos
      exact_mod_cast hpos
    let p : ℕ := ⌊α * (D : ℝ)⌋.toNat
    have hp_eq : (p : ℤ) = ⌊α * (D : ℝ)⌋ := Int.toNat_of_nonneg hfloor_pos.le
    have hp1 : 1 ≤ p := by omega
    have hpD : p < D := by omega
    have hαp : α = (p : ℝ) / (D : ℝ) := by
      rw [eq_div_iff hDpos.ne']
      have : (p : ℝ) = (⌊α * (D : ℝ)⌋ : ℝ) := by exact_mod_cast hp_eq
      linarith
    have hβD : β ≤ 1 / (D : ℝ) := by
      rw [le_div_iff₀ hDpos]
      linarith
    obtain ⟨p0, q0, hq0_ge, hp0_ge, hp0_lt, hcop, hq0_le, hdiv⟩ := reduce_rat_lt_one hp1 hpD
    refine ⟨p0, q0, hq0_ge, hp0_ge, hp0_lt, hcop, hαp.trans hdiv, ?_⟩
    have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by positivity
    have hq0_le_r : (q0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hq0_le
    exact hβD.trans (one_div_le_one_div_of_le hq0_pos hq0_le_r)
  · right
    have htermβ : gammaTerm α β D = 1 - β := by rw [htermM]; exact min_eq_right hmin
    have hnum : (⌊α * (D : ℝ)⌋ : ℝ) + 1 - (⌈β * (D : ℝ)⌉ : ℝ) = (1 - β) * (D : ℝ) := by
      rw [gammaTerm, div_eq_iff hDpos.ne'] at htermβ
      exact htermβ
    have hc_eq : (⌈β * (D : ℝ)⌉ : ℝ) = β * (D : ℝ) := by linarith
    have hf_eq : (⌊α * (D : ℝ)⌋ : ℝ) = (D : ℝ) - 1 := by linarith
    have hceil_pos : 0 < ⌈β * (D : ℝ)⌉ := by
      have hpos : (0 : ℝ) < (⌈β * (D : ℝ)⌉ : ℝ) := by
        rw [hc_eq]; exact mul_pos hβ0 hDpos
      exact_mod_cast hpos
    have hceil_lt : (⌈β * (D : ℝ)⌉ : ℤ) < (D : ℤ) := by
      have hlt : (⌈β * (D : ℝ)⌉ : ℝ) < (D : ℝ) := by
        rw [hc_eq]
        have : β * (D : ℝ) < 1 * (D : ℝ) := mul_lt_mul_of_pos_right hβ1 hDpos
        simpa using this
      exact_mod_cast hlt
    let r : ℕ := ⌈β * (D : ℝ)⌉.toNat
    have hr_eq : (r : ℤ) = ⌈β * (D : ℝ)⌉ := Int.toNat_of_nonneg hceil_pos.le
    have hr1 : 1 ≤ r := by omega
    have hrD : r < D := by omega
    have hβr : β = (r : ℝ) / (D : ℝ) := by
      rw [eq_div_iff hDpos.ne']
      have : (r : ℝ) = (⌈β * (D : ℝ)⌉ : ℝ) := by exact_mod_cast hr_eq
      linarith
    have hαD : 1 - 1 / (D : ℝ) ≤ α := by
      have h1 : (D : ℝ) - 1 ≤ α * (D : ℝ) := by linarith
      have h2 : ((D : ℝ) - 1) / (D : ℝ) ≤ α := by rwa [div_le_iff₀ hDpos]
      have h3 : ((D : ℝ) - 1) / (D : ℝ) = 1 - 1 / (D : ℝ) := by field_simp
      linarith
    obtain ⟨r0, s0, hs0_ge, hr0_ge, hr0_lt, hcop, hs0_le, hdiv⟩ := reduce_rat_lt_one hr1 hrD
    refine ⟨r0, s0, hs0_ge, hr0_ge, hr0_lt, hcop, hβr.trans hdiv, ?_⟩
    have hs0_pos : (0 : ℝ) < (s0 : ℝ) := by positivity
    have hs0_le_r : (s0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hs0_le
    have hinv : 1 / (D : ℝ) ≤ 1 / (s0 : ℝ) := one_div_le_one_div_of_le hs0_pos hs0_le_r
    linarith

private lemma gammaCrit_eq_min_of_inZT {α β : ℝ}
    (hβ0 : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) (hin : inZT α β) :
    gammaCrit α β = min α (1 - β) := by
  have hα0 : 0 < α := lt_of_lt_of_le hβ0 hβα
  have hβ1 : β < 1 := lt_of_le_of_lt hβα hα1
  apply le_antisymm (gammaCrit_le_min_kaufman_falconer hα0 hα1 hβ0 hβ1)
  rcases hin with ⟨p0, q0, hq0_ge, _, _, _, hαeq, hβle⟩ |
      ⟨r0, s0, hs0_ge, _, _, _, hβeq, hαge⟩
  · have hq0pos : (0 : ℝ) < (q0 : ℝ) := by positivity
    have hαq : α * (q0 : ℝ) = (p0 : ℝ) := by rw [hαeq]; field_simp
    have hfloor : (⌊α * (q0 : ℝ)⌋ : ℝ) = (p0 : ℝ) := by
      rw [hαq]
      have : (⌊(p0 : ℝ)⌋ : ℤ) = (p0 : ℤ) := Int.floor_natCast p0
      exact_mod_cast this
    have hβq_pos : 0 < β * (q0 : ℝ) := mul_pos hβ0 hq0pos
    have hβq_le : β * (q0 : ℝ) ≤ 1 := by rwa [le_div_iff₀ hq0pos] at hβle
    have hceil : (⌈β * (q0 : ℝ)⌉ : ℝ) = 1 := by
      have : ⌈β * (q0 : ℝ)⌉ = 1 := by
        rw [Int.ceil_eq_iff]
        exact ⟨by norm_num; exact hβq_pos, by norm_num; exact hβq_le⟩
      exact_mod_cast this
    have hterm : gammaTerm α β q0 = α := by
      rw [gammaTerm, hfloor, hceil, hαeq]
      ring
    have hle : gammaTerm α β q0 ≤ gammaCrit α β :=
      gammaTerm_le_gammaCrit hα0 hα1 hβ0 hβ1.le hq0_ge
    exact (min_le_left α (1 - β)).trans (by linarith)
  · have hs0pos : (0 : ℝ) < (s0 : ℝ) := by positivity
    have hβs : β * (s0 : ℝ) = (r0 : ℝ) := by rw [hβeq]; field_simp
    have hceil : (⌈β * (s0 : ℝ)⌉ : ℝ) = (r0 : ℝ) := by
      rw [hβs]
      have : (⌈(r0 : ℝ)⌉ : ℤ) = (r0 : ℤ) := Int.ceil_natCast r0
      exact_mod_cast this
    have hαs_ge : (s0 : ℝ) - 1 ≤ α * (s0 : ℝ) := by
      have h1 : (1 - 1 / (s0 : ℝ)) * (s0 : ℝ) ≤ α * (s0 : ℝ) :=
        mul_le_mul_of_nonneg_right hαge hs0pos.le
      have h2 : (1 - 1 / (s0 : ℝ)) * (s0 : ℝ) = (s0 : ℝ) - 1 := by field_simp
      linarith
    have hαs_lt : α * (s0 : ℝ) < (s0 : ℝ) := by
      have : α * (s0 : ℝ) < 1 * (s0 : ℝ) := mul_lt_mul_of_pos_right hα1 hs0pos
      simpa using this
    have hfloor : (⌊α * (s0 : ℝ)⌋ : ℝ) = (s0 : ℝ) - 1 := by
      have hZ : ⌊α * (s0 : ℝ)⌋ = (s0 : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; exact hαs_ge, by push_cast; linarith⟩
      have : (⌊α * (s0 : ℝ)⌋ : ℝ) = (((s0 : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hZ
      push_cast at this
      exact this
    have hterm : gammaTerm α β s0 = 1 - β := by
      rw [gammaTerm, hfloor, hceil, hβeq]
      field_simp
      ring
    have hle : gammaTerm α β s0 ≤ gammaCrit α β :=
      gammaTerm_le_gammaCrit hα0 hα1 hβ0 hβ1.le hs0_ge
    exact (min_le_right α (1 - β)).trans (by linarith)

theorem gammaCrit_eq_min_iff_inZT {α β : ℝ} (hβ0 : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) :
    gammaCrit α β = min α (1 - β) ↔ inZT α β :=
  ⟨inZT_of_gammaCrit_eq_min hβ0 hβα hα1, gammaCrit_eq_min_of_inZT hβ0 hβα hα1⟩

theorem gammaCrit_strict_lt_iff_not_mem_Z {α β : ℝ}
    (hβ0 : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) :
    gammaCrit α β < min α (1 - β) ↔ ¬ inZT α β := by
  have hα0 : 0 < α := lt_of_lt_of_le hβ0 hβα
  have hβ1 : β < 1 := lt_of_le_of_lt hβα hα1
  have hle : gammaCrit α β ≤ min α (1 - β) :=
    gammaCrit_le_min_kaufman_falconer hα0 hα1 hβ0 hβ1
  rw [← gammaCrit_eq_min_iff_inZT hβ0 hβα hα1]
  exact ⟨fun hlt heq => ne_of_lt hlt heq, fun hne => lt_of_le_of_ne hle hne⟩

private lemma floor_add_one_sub_ceil_of_int {x : ℝ} {k : ℤ} (hx : x = (k : ℝ)) :
    (⌊x⌋ : ℝ) + 1 - (⌈x⌉ : ℝ) = 1 := by
  rw [hx]
  simp

private lemma floor_add_one_sub_ceil_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, x = (k : ℝ)) :
    (⌊x⌋ : ℝ) + 1 - (⌈x⌉ : ℝ) = 0 := by
  have hlt : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) fun heq => hx ⟨⌊x⌋, heq.symm⟩
  have hceil : ⌈x⌉ = ⌊x⌋ + 1 := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; exact (Int.lt_floor_add_one x).le
  rw [hceil]
  push_cast
  ring

theorem gammaCrit_diagonal_rational {p0 q0 : ℕ}
    (hq0 : 2 ≤ q0) (hp0 : 1 ≤ p0) (hplt : p0 < q0) (hcop : Nat.Coprime p0 q0) :
    gammaCrit ((p0 : ℝ) / (q0 : ℝ)) ((p0 : ℝ) / (q0 : ℝ)) = 1 / (q0 : ℝ) := by
  set α : ℝ := (p0 : ℝ) / (q0 : ℝ)
  have hq0pos : (0 : ℝ) < (q0 : ℝ) := by positivity
  have hα0 : 0 < α := div_pos (by positivity) hq0pos
  have hα1 : α < 1 := by
    rw [div_lt_one hq0pos]
    exact_mod_cast hplt
  apply le_antisymm
  · refine csSup_le (gammaSet_nonempty α α) ?_
    rintro y (rfl | ⟨D, hD2, rfl⟩)
    · positivity
    · have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
      by_cases hint : ∃ k : ℤ, α * (D : ℝ) = (k : ℝ)
      · rcases hint with ⟨k, hk⟩
        rw [gammaTerm, floor_add_one_sub_ceil_of_int hk]
        have hkpos : 0 < k := by
          have : (0 : ℝ) < (k : ℝ) := by rw [← hk]; exact mul_pos hα0 hDpos
          exact_mod_cast this
        let m : ℕ := k.toNat
        have hm_eq : (m : ℤ) = k := Int.toNat_of_nonneg hkpos.le
        have hmul_r : (p0 : ℝ) * (D : ℝ) = (m : ℝ) * (q0 : ℝ) := by
          have hk' : ((p0 : ℝ) / (q0 : ℝ)) * (D : ℝ) = (m : ℝ) := by
            rw [hk]; exact_mod_cast hm_eq.symm
          have h1 : (p0 : ℝ) * (D : ℝ) / (q0 : ℝ) = (m : ℝ) := by
            rwa [div_mul_eq_mul_div] at hk'
          exact (div_eq_iff hq0pos.ne').mp h1
        have hmul : p0 * D = m * q0 := by exact_mod_cast hmul_r
        have hdvd : q0 ∣ p0 * D := ⟨m, by linarith⟩
        have hq0_dvd_D : q0 ∣ D := hcop.symm.dvd_of_dvd_mul_left hdvd
        have hq0_le_D : q0 ≤ D := Nat.le_of_dvd (by omega) hq0_dvd_D
        have hq0_le_r : (q0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hq0_le_D
        exact one_div_le_one_div_of_le hq0pos hq0_le_r
      · rw [gammaTerm, floor_add_one_sub_ceil_of_not_int hint, zero_div]
        positivity
  · have hαq : α * (q0 : ℝ) = ((p0 : ℤ) : ℝ) := by dsimp [α]; push_cast; field_simp
    have hterm : gammaTerm α α q0 = 1 / (q0 : ℝ) := by
      rw [gammaTerm, floor_add_one_sub_ceil_of_int hαq]
    rw [← hterm]
    exact gammaTerm_le_gammaCrit hα0 hα1 hα0 hα1.le hq0

theorem gammaCrit_diagonal_irrational {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) :
    gammaCrit α α = 0 := by
  apply le_antisymm
  · refine csSup_le (gammaSet_nonempty α α) ?_
    rintro y (rfl | ⟨D, hD2, rfl⟩)
    · exact le_rfl
    · have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
      have hnotint : ¬ ∃ k : ℤ, α * (D : ℝ) = (k : ℝ) := by
        rintro ⟨k, hk⟩
        apply hirr
        refine ⟨(k : ℚ) / (D : ℚ), ?_⟩
        push_cast
        rw [div_eq_iff hDpos.ne']
        exact hk.symm
      rw [gammaTerm, floor_add_one_sub_ceil_of_not_int hnotint, zero_div]
  · exact zero_le_gammaCrit hα0 hα1 hα0 hα1.le

theorem kaufman_falconer_gap_le_half {α β : ℝ}
    (hβ0 : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) :
    min α (1 - β) - gammaCrit α β ≤ 1 / 2 := by
  have hα0 : 0 < α := lt_of_lt_of_le hβ0 hβα
  have hβ1 : β ≤ 1 := (le_trans hβα hα1.le)
  rcases le_total α (1 / 2) with hle | hge
  · have h0 : 0 ≤ gammaCrit α β := zero_le_gammaCrit hα0 hα1 hβ0 hβ1
    have hmin : min α (1 - β) ≤ α := min_le_left _ _
    linarith
  · have hsub : α - β ≤ gammaCrit α β := alpha_sub_beta_le_gammaCrit hα0 hα1 hβ0 hβ1
    have hmin : min α (1 - β) ≤ 1 - β := min_le_right _ _
    linarith

theorem sup_kaufman_falconer_gap_eq_half {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : ℝ, 0 < β ∧ β ≤ α ∧ α < 1 ∧ 1 / 2 - ε < min α (1 - β) - gammaCrit α β := by
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / δ)
  let N : ℕ := max 1 N0
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNgt : 2 / δ < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 1 N0)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hfrac_pos : 0 < Real.sqrt 2 / (N : ℝ) := div_pos hsqrt_pos hNpos
  have hfrac_lt_δ : Real.sqrt 2 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]
    have h1 : 2 < δ * (N : ℝ) := by rwa [div_lt_iff₀ hδpos, mul_comm] at hNgt
    linarith
  let α : ℝ := 1 / 2 - Real.sqrt 2 / (N : ℝ)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hαhalf : α < 1 / 2 := by dsimp [α]; linarith
  have hα1 : α < 1 := by linarith
  have hirr : Irrational α := by
    rintro ⟨q, hq⟩
    apply irrational_sqrt_two
    refine ⟨((1 / 2 : ℚ) - q) * (N : ℚ), ?_⟩
    push_cast
    have hα_def : (q : ℝ) = 1 / 2 - Real.sqrt 2 / (N : ℝ) := hq
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp at hα_def ⊢
    linarith
  have hG : gammaCrit α α = 0 := gammaCrit_diagonal_irrational hα0 hα1 hirr
  refine ⟨α, α, hα0, le_rfl, hα1, ?_⟩
  rw [hG, sub_zero, min_eq_left (by linarith)]
  dsimp [α]
  linarith

/-! ## Section 4: Algebraic Sharpness and Projective Geometric Identities -/

theorem sturmian_sumset_subset {θ α β γ : ℝ} (hsum : β + γ ≤ α) (hα1 : α < 1)
    {n1 n2 : ℕ} (h1 : Int.fract ((n1 : ℝ) * θ) < β) (h2 : Int.fract ((n2 : ℝ) * θ) < γ) :
    Int.fract (((n1 + n2 : ℕ) : ℝ) * θ) < α := by
  have hadd : ((n1 + n2 : ℕ) : ℝ) * θ =
      ((⌊(n1 : ℝ) * θ⌋ + ⌊(n2 : ℝ) * θ⌋ : ℤ) : ℝ) +
        (Int.fract ((n1 : ℝ) * θ) + Int.fract ((n2 : ℝ) * θ)) := by
    push_cast
    simp only [Int.fract]
    ring
  rw [hadd, Int.fract_intCast_add]
  have hnn : 0 ≤ Int.fract ((n1 : ℝ) * θ) + Int.fract ((n2 : ℝ) * θ) :=
    add_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _)
  have hlt1 : Int.fract ((n1 : ℝ) * θ) + Int.fract ((n2 : ℝ) * θ) < 1 := by linarith
  rw [Int.fract_eq_self.mpr ⟨hnn, hlt1⟩]
  linarith

theorem rd_module_sumset_subset {D b c : ℕ} (hbc : b + c - 1 ≤ D)
    {n1 n2 : ℕ} (h1 : n1 % D < b) (h2 : n2 % D < c) :
    (n1 + n2) % D < b + c - 1 := by
  rw [Nat.add_mod]
  have hsum_lt : n1 % D + n2 % D < b + c - 1 := by omega
  have hsum_lt_D : n1 % D + n2 % D < D := lt_of_lt_of_le hsum_lt hbc
  rw [Nat.mod_eq_of_lt hsum_lt_D]
  exact hsum_lt

theorem three_slope_cross_ratio_identity {R : Type*} [CommRing R]
    (x y c1 c2 c3 c : R) :
    let w1 := c3 - c2
    let w2 := c1 - c3
    let xi := x + c1 * y
    let eta := x + c2 * y
    let al := (c - c2) * (c1 - c3)
    let be := (c1 - c) * (c3 - c2)
    w1 * xi + w2 * eta = (c1 - c2) * (x + c3 * y) ∧
      al * (w1 * xi) + be * (w2 * eta) = w1 * w2 * (c1 - c2) * (x + c * y) := by
  dsimp only
  constructor <;> ring

theorem projective_T1_projection_identity {K : Type*} [Field K]
    (x y x0 c0 b0 c t_r2 : K)
    (hden : y - c0 * x - b0 ≠ 0)
    (hline : y - (c0 * x0 + b0) = c * (x - x0))
    (hc : c - c0 ≠ 0)
    (hx : x - x0 ≠ 0) :
    t_r2 * (x / (y - c0 * x - b0)) + (-x0) * (t_r2 / (y - c0 * x - b0)) =
      t_r2 / (c - c0) := by
  have hden_eq : y - c0 * x - b0 = (c - c0) * (x - x0) := by
    linear_combination hline
  have h1 : (t_r2 * (x / (y - c0 * x - b0)) + (-x0) * (t_r2 / (y - c0 * x - b0))) *
      (y - c0 * x - b0) = t_r2 * (x - x0) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  rw [← eq_div_iff hden] at h1
  rw [h1, hden_eq]
  field_simp [hc, hx]

end CharpKneserGMT.KneserThomaeThresholds
