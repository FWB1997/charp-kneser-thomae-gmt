import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Pointwise

namespace CharpKneserGMT.FiniteDysonMannBohr

/-!
# Part 1: Exact Finite-Scale Dyson-Mann-Kneser Theorem (Link 4c)

Zero-error finite-scale Dyson-Mann theorem on `[0, m)` proved by strong induction
on `B.card`, together with the integer-ceiling Mann-Kneser corollary.
-/

private lemma card_filter_lt_add_shift {A : Finset ℕ} {k b : ℕ} (hb : b ≤ k)
    (hshift : ∀ a ∈ A, a < k - b → a + b ∈ A) :
    (A.filter (· < b)).card + (A.filter (· < k - b)).card ≤ (A.filter (· < k)).card := by
  have hdisj : Disjoint (A.filter (· < b)) (A.filter (fun x => b ≤ x ∧ x < k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    omega
  have hsub_union :
      A.filter (· < b) ∪ A.filter (fun x => b ≤ x ∧ x < k) ⊆ A.filter (· < k) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hA, hlt⟩ | ⟨hA, _, hlt⟩
    · exact ⟨hA, lt_of_lt_of_le hlt hb⟩
    · exact ⟨hA, hlt⟩
  have hinj :
      (A.filter (· < k - b)).card ≤ (A.filter (fun x => b ≤ x ∧ x < k)).card := by
    refine Finset.card_le_card_of_injOn (fun a => a + b) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
      exact ⟨hshift a ha.1 ha.2, by omega, by omega⟩
    · intro a1 _ a2 _ h
      dsimp only at h
      omega
  calc
    (A.filter (· < b)).card + (A.filter (· < k - b)).card
        ≤ (A.filter (· < b)).card + (A.filter (fun x => b ≤ x ∧ x < k)).card :=
          Nat.add_le_add_left hinj _
    _ = (A.filter (· < b) ∪ A.filter (fun x => b ≤ x ∧ x < k)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (A.filter (· < k)).card := Finset.card_le_card hsub_union

private lemma base_case_dyson_mann (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (A B : Finset ℕ) (hA_sub : ∀ a ∈ A, a < m) (hB_sub : ∀ b ∈ B, b < m)
    (h0B : 0 ∈ B)
    (hpref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      θ * (r : ℝ) + 1 ≤ ((A.filter (· < r)).card : ℝ) + ((B.filter (· < r)).card : ℝ))
    (hclosed : ∀ a ∈ A, ∀ b ∈ B, a + b < m → a + b ∈ A) :
    θ * (m : ℝ) ≤ (A.card : ℝ) := by
  have hA_eq : A.filter (· < m) = A := Finset.filter_true_of_mem (fun a ha => hA_sub a ha)
  by_cases hBpos : (B.erase 0).Nonempty
  · set b₁ : ℕ := (B.erase 0).min' hBpos
    have hb1_mem_erase : b₁ ∈ B.erase 0 := Finset.min'_mem _ hBpos
    have hb1_ne0 : b₁ ≠ 0 := (Finset.mem_erase.mp hb1_mem_erase).1
    have hb1_mem : b₁ ∈ B := (Finset.mem_erase.mp hb1_mem_erase).2
    have hb1_pos : 0 < b₁ := Nat.pos_of_ne_zero hb1_ne0
    have hb1_lt_m : b₁ < m := hB_sub b₁ hb1_mem
    have hB_filt : ∀ r : ℕ, 1 ≤ r → r ≤ b₁ → B.filter (· < r) = {0} := by
      intro r hr1 hrb1
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxB, hxr⟩
        by_contra hx0
        have hx_er : x ∈ B.erase 0 := Finset.mem_erase.mpr ⟨hx0, hxB⟩
        have hle : b₁ ≤ x := Finset.min'_le _ _ hx_er
        omega
      · rintro rfl
        exact ⟨h0B, by omega⟩
    have hA_le_b1 : ∀ r : ℕ, r ≤ b₁ → θ * (r : ℝ) ≤ ((A.filter (· < r)).card : ℝ) := by
      intro r hrb1
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp
      · have h1 := hpref r hrpos (le_trans hrb1 hb1_lt_m.le)
        rw [hB_filt r hrpos hrb1, Finset.card_singleton] at h1
        push_cast at h1
        linarith
    have hA_all : ∀ k : ℕ, k ≤ m → θ * (k : ℝ) ≤ ((A.filter (· < k)).card : ℝ) := by
      intro k
      refine Nat.strongRecOn k ?_
      intro k ih hkm
      by_cases hkb : k ≤ b₁
      · exact hA_le_b1 k hkb
      · push Not at hkb
        have hkm_sub : k - b₁ < k := by omega
        have hih := ih (k - b₁) hkm_sub (by omega)
        have h1 := hA_le_b1 b₁ le_rfl
        have hcard := card_filter_lt_add_shift hkb.le (fun a ha hlt =>
          hclosed a ha b₁ hb1_mem (by omega))
        have hcardR : ((A.filter (· < b₁)).card : ℝ) + ((A.filter (· < k - b₁)).card : ℝ) ≤
            ((A.filter (· < k)).card : ℝ) := by exact_mod_cast hcard
        have hk_cast : (b₁ : ℝ) + ((k - b₁ : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hkb.le
        rw [← hk_cast, mul_add]
        linarith
    have hm_bound := hA_all m le_rfl
    rwa [hA_eq] at hm_bound
  · have hB_eq : B.filter (· < m) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxB, _⟩
        by_contra hx0
        exact hBpos ⟨x, Finset.mem_erase.mpr ⟨hx0, hxB⟩⟩
      · rintro rfl
        exact ⟨h0B, by omega⟩
    have h1 := hpref m hm le_rfl
    rw [hA_eq, hB_eq, Finset.card_singleton] at h1
    push_cast at h1
    linarith

/-- **Link 4c (Exact Finite-Scale Dyson-Mann Theorem)**:
Zero-error finite-scale Dyson-Mann inequality on `[0, m)`. -/
theorem exact_finite_dyson_mann (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (_hθ : θ ≤ 1)
    (A B : Finset ℕ) (hA_sub : ∀ a ∈ A, a < m) (hB_sub : ∀ b ∈ B, b < m)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hpref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      θ * (r : ℝ) + 1 ≤ ((A.filter (· < r)).card : ℝ) + ((B.filter (· < r)).card : ℝ)) :
    θ * (m : ℝ) ≤ ((((A + B).filter (· < m)).card) : ℝ) := by
  suffices hmain : ∀ n : ℕ, ∀ A B : Finset ℕ, B.card = n →
      (∀ a ∈ A, a < m) → (∀ b ∈ B, b < m) → 0 ∈ A → 0 ∈ B →
      (∀ r : ℕ, 1 ≤ r → r ≤ m →
        θ * (r : ℝ) + 1 ≤ ((A.filter (· < r)).card : ℝ) + ((B.filter (· < r)).card : ℝ)) →
      θ * (m : ℝ) ≤ ((((A + B).filter (· < m)).card) : ℝ) by
    exact hmain B.card A B rfl hA_sub hB_sub h0A h0B hpref
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih A B hBcard hA_sub hB_sub h0A h0B hpref
  let E : Finset ℕ := A.filter (fun x => ∃ b ∈ B, x + b < m ∧ x + b ∉ A)
  by_cases hE : E.Nonempty
  · set e : ℕ := E.min' hE
    have he_mem_E : e ∈ E := Finset.min'_mem E hE
    simp only [E, Finset.mem_filter] at he_mem_E
    rcases he_mem_E with ⟨heA, b₀, hb0B, heb0_lt, heb0_notA⟩
    have he_lt_m : e < m := hA_sub e heA
    have hmin : ∀ x ∈ A, x < e → ∀ b ∈ B, x + b < m → x + b ∈ A := by
      intro x hxA hxe b hbB hxb_lt
      by_contra hxb_notA
      have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hxA, b, hbB, hxb_lt, hxb_notA⟩
      have hle : e ≤ x := Finset.min'_le E x hxE
      omega
    let A' : Finset ℕ := A ∪ ((B.image (fun b => e + b)).filter (· < m))
    let B' : Finset ℕ := B.filter (fun b => e + b ∈ A)
    have hA'_sub : ∀ a ∈ A', a < m := by
      intro a ha
      simp only [A', Finset.mem_union, Finset.mem_filter, Finset.mem_image] at ha
      rcases ha with haA | ⟨_, ha_lt⟩
      · exact hA_sub a haA
      · exact ha_lt
    have hB'_sub : ∀ b ∈ B', b < m := fun b hb => hB_sub b (Finset.mem_filter.mp hb).1
    have h0A' : 0 ∈ A' := Finset.mem_union_left _ h0A
    have h0B' : 0 ∈ B' := Finset.mem_filter.mpr ⟨h0B, by simpa using heA⟩
    have hB'_card_lt : B'.card < n := by
      rw [← hBcard]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have : b₀ ∈ B' := heq ▸ hb0B
      exact heb0_notA (Finset.mem_filter.mp this).2
    have hsum_sub : (A' + B').filter (· < m) ⊆ (A + B).filter (· < m) := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      rcases hz with ⟨hz_add, hz_lt⟩
      refine ⟨?_, hz_lt⟩
      rcases Finset.mem_add.mp hz_add with ⟨a', ha', b', hb', rfl⟩
      have hb'B : b' ∈ B := (Finset.mem_filter.mp hb').1
      have heb'A : e + b' ∈ A := (Finset.mem_filter.mp hb').2
      simp only [A', Finset.mem_union, Finset.mem_filter, Finset.mem_image] at ha'
      rcases ha' with ha'A | ⟨⟨b, hbB, rfl⟩, _⟩
      · exact Finset.mem_add.mpr ⟨a', ha'A, b', hb'B, rfl⟩
      · exact Finset.mem_add.mpr ⟨e + b', heb'A, b, hbB, by omega⟩
    have hpref' : ∀ r : ℕ, 1 ≤ r → r ≤ m →
        θ * (r : ℝ) + 1 ≤ ((A'.filter (· < r)).card : ℝ) + ((B'.filter (· < r)).card : ℝ) := by
      intro r hr1 hrm
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · have hA'_eq : A'.filter (· < r) = (A.filter (· < r)) ∪ (B.filter (· < r)) := by
          ext x
          simp only [A', he0, zero_add, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hxA | ⟨⟨b, hbB, rfl⟩, _⟩, hxr⟩
            · exact Or.inl ⟨hxA, hxr⟩
            · exact Or.inr ⟨hbB, hxr⟩
          · rintro (⟨hxA, hxr⟩ | ⟨hxB, hxr⟩)
            · exact ⟨Or.inl hxA, hxr⟩
            · exact ⟨Or.inr ⟨⟨x, hxB, rfl⟩, hB_sub x hxB⟩, hxr⟩
        have hB'_eq : B'.filter (· < r) = (A.filter (· < r)) ∩ (B.filter (· < r)) := by
          ext x
          simp only [B', he0, zero_add, Finset.mem_filter, Finset.mem_inter]
          tauto
        rw [hA'_eq, hB'_eq]
        have hcard := Finset.card_union_add_card_inter (A.filter (· < r)) (B.filter (· < r))
        have hcardR :
            (((A.filter (· < r) ∪ B.filter (· < r)).card : ℝ) +
             ((A.filter (· < r) ∩ B.filter (· < r)).card : ℝ)) =
            ((A.filter (· < r)).card : ℝ) + ((B.filter (· < r)).card : ℝ) := by
          exact_mod_cast hcard
        rw [hcardR]
        exact hpref r hr1 hrm
      · have hA_le_e : ∀ s : ℕ, 1 ≤ s → s ≤ e →
            θ * (s : ℝ) ≤ ((A.filter (· < s)).card : ℝ) := by
          intro s hs1 hse
          have hbase := base_case_dyson_mann s hs1 θ (A.filter (· < s)) (B.filter (· < s))
            (fun a ha => (Finset.mem_filter.mp ha).2)
            (fun b hb => (Finset.mem_filter.mp hb).2)
            (Finset.mem_filter.mpr ⟨h0B, by omega⟩)
            (fun r' hr'1 hr's => by
              have hAf : (A.filter (· < s)).filter (· < r') = A.filter (· < r') := by
                ext x; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
              have hBf : (B.filter (· < s)).filter (· < r') = B.filter (· < r') := by
                ext x; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
              rw [hAf, hBf]
              exact hpref r' hr'1 (by omega))
            (fun a ha b hb hab => by
              simp only [Finset.mem_filter] at ha hb ⊢
              exact ⟨hmin a ha.1 (by omega) b hb.1 (by omega), hab⟩)
          exact hbase
        by_cases hre : r ≤ e
        · have hA_sub' : A.filter (· < r) ⊆ A'.filter (· < r) := by
            intro x hx
            simp only [A', Finset.mem_filter, Finset.mem_union] at hx ⊢
            exact ⟨Or.inl hx.1, hx.2⟩
          have hB'_pos : 1 ≤ (B'.filter (· < r)).card :=
            Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0B', by omega⟩⟩
          have h1 := hA_le_e r hr1 hre
          have h2 : ((A.filter (· < r)).card : ℝ) ≤ ((A'.filter (· < r)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hA_sub'
          have h3 : (1 : ℝ) ≤ ((B'.filter (· < r)).card : ℝ) := by exact_mod_cast hB'_pos
          linarith
        · push Not at hre
          let X : Finset ℕ := A.filter (· < r)
          let Y : Finset ℕ := (B.filter (· < r - e)).image (fun b => e + b)
          have hA'_union : A'.filter (· < r) = X ∪ Y := by
            ext x
            simp only [A', X, Y, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨hxA | ⟨⟨b, hbB, rfl⟩, _⟩, hxr⟩
              · exact Or.inl ⟨hxA, hxr⟩
              · exact Or.inr ⟨b, ⟨hbB, by omega⟩, rfl⟩
            · rintro (⟨hxA, hxr⟩ | ⟨b, ⟨hbB, hbr⟩, rfl⟩)
              · exact ⟨Or.inl hxA, hxr⟩
              · exact ⟨Or.inr ⟨⟨b, hbB, rfl⟩, by omega⟩, by omega⟩
          have hXY_inter : X ∩ Y = (B'.filter (· < r - e)).image (fun b => e + b) := by
            ext x
            simp only [X, Y, B', Finset.mem_inter, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨hxA, _⟩, ⟨b, ⟨hbB, hbr⟩, rfl⟩⟩
              exact ⟨b, ⟨⟨hbB, hxA⟩, hbr⟩, rfl⟩
            · rintro ⟨b, ⟨⟨hbB, hebA⟩, hbr⟩, rfl⟩
              exact ⟨⟨hebA, by omega⟩, ⟨b, ⟨hbB, hbr⟩, rfl⟩⟩
          have hinj_add : Function.Injective (fun b : ℕ => e + b) := fun _ _ h => Nat.add_left_cancel h
          have hY_card : Y.card = (B.filter (· < r - e)).card :=
            Finset.card_image_of_injective _ hinj_add
          have hXY_card : (X ∩ Y).card = (B'.filter (· < r - e)).card := by
            rw [hXY_inter, Finset.card_image_of_injective _ hinj_add]
          have hB'_mono : (B'.filter (· < r - e)).card ≤ (B'.filter (· < r)).card :=
            Finset.card_le_card (fun x hx => by
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, by omega⟩)
          have h_ie_nat :
              (A.filter (· < r)).card + (B.filter (· < r - e)).card ≤
              (A'.filter (· < r)).card + (B'.filter (· < r)).card := by
            have hcu := Finset.card_union_add_card_inter X Y
            rw [← hA'_union, hY_card, hXY_card] at hcu
            dsimp only [X] at hcu
            omega
          have h_ie :
              ((A.filter (· < r)).card : ℝ) + ((B.filter (· < r - e)).card : ℝ) ≤
              ((A'.filter (· < r)).card : ℝ) + ((B'.filter (· < r)).card : ℝ) := by
            exact_mod_cast h_ie_nat
          let B_hi : Finset ℕ := B.filter (fun b => r - e ≤ b ∧ b < r)
          by_cases hBhi : B_hi.Nonempty
          · set bstar : ℕ := B_hi.min' hBhi
            have hbstar_mem : bstar ∈ B_hi := Finset.min'_mem B_hi hBhi
            simp only [B_hi, Finset.mem_filter] at hbstar_mem
            rcases hbstar_mem with ⟨hbstarB, hbstar_ge, hbstar_lt⟩
            have hB_eq : B.filter (· < bstar) = B.filter (· < r - e) := by
              ext b
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hbB, hb_lt⟩
                refine ⟨hbB, ?_⟩
                by_contra hnot
                have hb_hi : b ∈ B_hi := Finset.mem_filter.mpr ⟨hbB, by omega, by omega⟩
                have hle := Finset.min'_le B_hi b hb_hi
                omega
              · rintro ⟨hbB, hb_lt⟩
                exact ⟨hbB, by omega⟩
            have hA_split := card_filter_lt_add_shift hbstar_lt.le (fun a ha hlt =>
              hmin a ha (by omega) bstar hbstarB (by omega))
            have hA_splitR :
                ((A.filter (· < bstar)).card : ℝ) + ((A.filter (· < r - bstar)).card : ℝ) ≤
                ((A.filter (· < r)).card : ℝ) := by exact_mod_cast hA_split
            have h1 := hpref bstar (by omega) (by omega)
            rw [hB_eq] at h1
            have h2 := hA_le_e (r - bstar) (by omega) (by omega)
            have hr_cast : (bstar : ℝ) + ((r - bstar : ℕ) : ℝ) = (r : ℝ) := by
              exact_mod_cast Nat.add_sub_of_le hbstar_lt.le
            rw [← hr_cast, mul_add]
            linarith
          · have hB_eq : B.filter (· < r) = B.filter (· < r - e) := by
              ext b
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hbB, hbr⟩
                refine ⟨hbB, ?_⟩
                by_contra hnot
                exact hBhi ⟨b, Finset.mem_filter.mpr ⟨hbB, by omega, hbr⟩⟩
              · rintro ⟨hbB, hbr⟩
                exact ⟨hbB, by omega⟩
            have h1 := hpref r hr1 hrm
            rw [hB_eq] at h1
            linarith
    have hih := ih B'.card hB'_card_lt A' B' rfl hA'_sub hB'_sub h0A' h0B' hpref'
    have hcard_mono : ((((A' + B').filter (· < m)).card) : ℝ) ≤
        ((((A + B).filter (· < m)).card) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsum_sub
    exact le_trans hih hcard_mono
  · have hclosed : ∀ a ∈ A, ∀ b ∈ B, a + b < m → a + b ∈ A := by
      intro a ha b hb hab
      by_contra hnot
      exact hE ⟨a, Finset.mem_filter.mpr ⟨ha, b, hb, hab, hnot⟩⟩
    have hbase := base_case_dyson_mann m hm θ A B hA_sub hB_sub h0B hpref hclosed
    have hA_in_sum : A ⊆ (A + B).filter (· < m) := by
      intro a ha
      refine Finset.mem_filter.mpr ⟨?_, hA_sub a ha⟩
      exact Finset.mem_add.mpr ⟨a, ha, 0, h0B, add_zero a⟩
    have hcard_le : (A.card : ℝ) ≤ ((((A + B).filter (· < m)).card) : ℝ) := by
      exact_mod_cast Finset.card_le_card hA_in_sum
    exact le_trans hbase hcard_le

/-- **Link 4c Corollary (Exact Finite-Scale Mann-Kneser Theorem, `Nat.ceil` version)**:
Integer rounding of prefix lower bounds `|A ∩ [0, r)| ≥ β r`, `|B ∩ [0, r)| ≥ γ r`
feeds directly into `exact_finite_dyson_mann`. -/
theorem exact_finite_mann_kneser (m : ℕ) (hm : 1 ≤ m) (β γ θ : ℝ) (hθ : θ ≤ 1)
    (A B : Finset ℕ) (hA_sub : ∀ a ∈ A, a < m) (hB_sub : ∀ b ∈ B, b < m)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hA_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m → β * (r : ℝ) ≤ ((A.filter (· < r)).card : ℝ))
    (hB_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m → γ * (r : ℝ) ≤ ((B.filter (· < r)).card : ℝ))
    (hθ_bound : ∀ D : ℕ, 2 ≤ D →
      θ ≤ ((⌈β * (D : ℝ)⌉₊ : ℝ) + (⌈γ * (D : ℝ)⌉₊ : ℝ) - 1) / (D : ℝ)) :
    θ * (m : ℝ) ≤ ((((A + B).filter (· < m)).card) : ℝ) := by
  refine exact_finite_dyson_mann m hm θ hθ A B hA_sub hB_sub h0A h0B ?_
  intro r hr1 hrm
  by_cases hr_eq : r = 1
  · subst hr_eq
    have hA1 : 1 ≤ (A.filter (· < 1)).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0A, by omega⟩⟩
    have hB1 : 1 ≤ (B.filter (· < 1)).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0B, by omega⟩⟩
    have hA1R : (1 : ℝ) ≤ ((A.filter (· < 1)).card : ℝ) := by exact_mod_cast hA1
    have hB1R : (1 : ℝ) ≤ ((B.filter (· < 1)).card : ℝ) := by exact_mod_cast hB1
    push_cast
    linarith
  · have hr2 : 2 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hAc : ⌈β * (r : ℝ)⌉₊ ≤ (A.filter (· < r)).card :=
      Nat.ceil_le.mpr (hA_pref r hr1 hrm)
    have hBc : ⌈γ * (r : ℝ)⌉₊ ≤ (B.filter (· < r)).card :=
      Nat.ceil_le.mpr (hB_pref r hr1 hrm)
    have hAcR : (⌈β * (r : ℝ)⌉₊ : ℝ) ≤ ((A.filter (· < r)).card : ℝ) := by exact_mod_cast hAc
    have hBcR : (⌈γ * (r : ℝ)⌉₊ : ℝ) ≤ ((B.filter (· < r)).card : ℝ) := by exact_mod_cast hBc
    have hbd := hθ_bound r hr2
    have hmul : θ * (r : ℝ) ≤ (⌈β * (r : ℝ)⌉₊ : ℝ) + (⌈γ * (r : ℝ)⌉₊ : ℝ) - 1 :=
      (le_div_iff₀ hr_pos).mp hbd
    linarith

/-- **`Int.ceil` wrapper for `exact_finite_mann_kneser`** (for callers using `⌈·⌉ : ℤ`). -/
theorem exact_finite_mann_kneser_int (m : ℕ) (hm : 1 ≤ m) (β γ θ : ℝ) (hθ : θ ≤ 1)
    (A B : Finset ℕ) (hA_sub : ∀ a ∈ A, a < m) (hB_sub : ∀ b ∈ B, b < m)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hA_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m → β * (r : ℝ) ≤ ((A.filter (· < r)).card : ℝ))
    (hB_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m → γ * (r : ℝ) ≤ ((B.filter (· < r)).card : ℝ))
    (hθ_bound : ∀ D : ℕ, 2 ≤ D →
      θ ≤ ((⌈β * (D : ℝ)⌉ : ℝ) + (⌈γ * (D : ℝ)⌉ : ℝ) - 1) / (D : ℝ)) :
    θ * (m : ℝ) ≤ ((((A + B).filter (· < m)).card) : ℝ) := by
  refine exact_finite_dyson_mann m hm θ hθ A B hA_sub hB_sub h0A h0B ?_
  intro r hr1 hrm
  by_cases hr_eq : r = 1
  · subst hr_eq
    have hA1 : (1 : ℝ) ≤ ((A.filter (· < 1)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0A, by omega⟩⟩
    have hB1 : (1 : ℝ) ≤ ((B.filter (· < 1)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0B, by omega⟩⟩
    push_cast
    linarith
  · have hr2 : 2 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hAc : ⌈β * (r : ℝ)⌉ ≤ ((A.filter (· < r)).card : ℤ) :=
      Int.ceil_le.mpr (by exact_mod_cast hA_pref r hr1 hrm)
    have hBc : ⌈γ * (r : ℝ)⌉ ≤ ((B.filter (· < r)).card : ℤ) :=
      Int.ceil_le.mpr (by exact_mod_cast hB_pref r hr1 hrm)
    have hAcR : (⌈β * (r : ℝ)⌉ : ℝ) ≤ ((A.filter (· < r)).card : ℝ) := by exact_mod_cast hAc
    have hBcR : (⌈γ * (r : ℝ)⌉ : ℝ) ≤ ((B.filter (· < r)).card : ℝ) := by exact_mod_cast hBc
    have hmul : θ * (r : ℝ) ≤ (⌈β * (r : ℝ)⌉ : ℝ) + (⌈γ * (r : ℝ)⌉ : ℝ) - 1 :=
      (le_div_iff₀ hr_pos).mp (hθ_bound r hr2)
    linarith

/-!
# Part 2: Maximal-Shift Additive-Error Elimination (Link 4b)

Eliminates additive error `- ε₁ * m` from noisy prefix bounds at the cost of
reducing the linear slope by `√ε₁` and trimming the interval length by at most `2 √ε₁ m`.
-/

private lemma exists_maximal_shift_single (m : ℕ) (hm : 1 ≤ m) (A : Finset ℕ)
    (β₁ ε₁ : ℝ) (hε₁ : 0 < ε₁)
    (hA_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      β₁ * (r : ℝ) - ε₁ * (m : ℝ) ≤ ((A.filter (· < r)).card : ℝ)) :
    ∃ r₀ : ℕ, r₀ ≤ m ∧ (r₀ : ℝ) ≤ Real.sqrt ε₁ * (m : ℝ) ∧
      ∀ r : ℕ, r₀ + r ≤ m →
        (β₁ - Real.sqrt ε₁) * (r : ℝ) ≤
          ((A.filter (· < r₀ + r)).card : ℝ) - ((A.filter (· < r₀)).card : ℝ) := by
  let β₂ : ℝ := β₁ - Real.sqrt ε₁
  let F : ℕ → ℝ := fun r => β₂ * (r : ℝ) - ((A.filter (· < r)).card : ℝ)
  have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨r₀, hr0_mem, hr0_max⟩ := Finset.exists_max_image (Finset.range (m + 1)) F hne
  have hr0_le : r₀ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0_mem)
  have hF0_le : 0 ≤ F r₀ := by
    have h0 := hr0_max 0 (Finset.mem_range.mpr (by omega))
    simpa [F] using h0
  have hr0_bd : (r₀ : ℝ) ≤ Real.sqrt ε₁ * (m : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hsqrt_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hr0_pos_R : (0 : ℝ) < (r₀ : ℝ) := lt_trans (mul_pos hsqrt_pos hm_pos) hlt
    have hr0_ge1 : 1 ≤ r₀ := by
      by_contra h0
      have hr0_eq0 : r₀ = 0 := by omega
      rw [hr0_eq0] at hr0_pos_R
      norm_num at hr0_pos_R
    have hpref := hA_pref r₀ hr0_ge1 hr0_le
    have hsq : Real.sqrt ε₁ * Real.sqrt ε₁ = ε₁ := Real.mul_self_sqrt hε₁.le
    have hmul : Real.sqrt ε₁ * (Real.sqrt ε₁ * (m : ℝ)) < Real.sqrt ε₁ * (r₀ : ℝ) :=
      mul_lt_mul_of_pos_left hlt hsqrt_pos
    have hF_neg : F r₀ < 0 := by
      dsimp only [F, β₂]
      nlinarith
    linarith
  refine ⟨r₀, hr0_le, hr0_bd, ?_⟩
  intro r hr_le
  have hmax := hr0_max (r₀ + r) (Finset.mem_range.mpr (by omega))
  dsimp only [F, β₂] at hmax
  push_cast at hmax
  linarith

private lemma shifted_filter_card (A : Finset ℕ) (r₀ m' r : ℕ) (hr : r ≤ m') :
    (((A.filter (fun a => r₀ ≤ a ∧ a < r₀ + m')).image (fun a => a - r₀)).filter (· < r)).card +
      (A.filter (· < r₀)).card = (A.filter (· < r₀ + r)).card := by
  set S := (A.filter (fun a => r₀ ≤ a ∧ a < r₀ + m')).image (fun a => a - r₀)
  have hS_eq : S.filter (· < r) =
      (A.filter (fun a => r₀ ≤ a ∧ a < r₀ + r)).image (fun a => a - r₀) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ⟨haA, ha_ge, _⟩, rfl⟩, hxr⟩
      exact ⟨a, ⟨haA, ha_ge, by omega⟩, rfl⟩
    · rintro ⟨a, ⟨haA, ha_ge, ha_lt⟩, rfl⟩
      exact ⟨⟨a, ⟨haA, ha_ge, by omega⟩, rfl⟩, by omega⟩
  have hcard_img :
      (S.filter (· < r)).card = (A.filter (fun a => r₀ ≤ a ∧ a < r₀ + r)).card := by
    rw [hS_eq]
    refine Finset.card_image_of_injOn ?_
    intro a1 ha1 a2 ha2 h
    simp only [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
    dsimp only at h
    omega
  have hdisj : Disjoint (A.filter (fun a => r₀ ≤ a ∧ a < r₀ + r)) (A.filter (· < r₀)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_filter] at ha1 ha2
    omega
  have hunion :
      A.filter (fun a => r₀ ≤ a ∧ a < r₀ + r) ∪ A.filter (· < r₀) = A.filter (· < r₀ + r) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨haA, _, hlt⟩ | ⟨haA, hlt⟩)
      · exact ⟨haA, hlt⟩
      · exact ⟨haA, by omega⟩
    · rintro ⟨haA, hlt⟩
      by_cases hge : r₀ ≤ a
      · exact Or.inl ⟨haA, hge, hlt⟩
      · exact Or.inr ⟨haA, by omega⟩
  rw [hcard_img, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Link 4b (Maximal-Shift Additive-Error Elimination)**:
Produces shifted subsets `A_star, B_star ⊆ [0, m - r₀ - s₀)` containing `0`, satisfying
ZERO-ERROR prefix lower bounds with slopes `β₁ - √ε₁` and `γ₁ - √ε₁`, and whose sumset
on `[0, m - r₀ - s₀)` has cardinality at most `|((A_tilde + B_tilde).filter (· < m))|`. -/
theorem maximal_shift_zero_error (m : ℕ) (hm : 1 ≤ m)
    (A_tilde B_tilde : Finset ℕ)
    (β₁ γ₁ ε₁ : ℝ) (hε₁ : 0 < ε₁)
    (hβ₂ : 0 < β₁ - Real.sqrt ε₁) (hγ₂ : 0 < γ₁ - Real.sqrt ε₁)
    (hsqrt : 2 * Real.sqrt ε₁ < 1)
    (hA_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      β₁ * (r : ℝ) - ε₁ * (m : ℝ) ≤ ((A_tilde.filter (· < r)).card : ℝ))
    (hB_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      γ₁ * (r : ℝ) - ε₁ * (m : ℝ) ≤ ((B_tilde.filter (· < r)).card : ℝ)) :
    ∃ (r₀ s₀ : ℕ) (A_star B_star : Finset ℕ),
      (r₀ : ℝ) ≤ Real.sqrt ε₁ * (m : ℝ) ∧
      (s₀ : ℝ) ≤ Real.sqrt ε₁ * (m : ℝ) ∧
      1 ≤ m - r₀ - s₀ ∧
      (∀ a ∈ A_star, a < m - r₀ - s₀) ∧
      (∀ b ∈ B_star, b < m - r₀ - s₀) ∧
      0 ∈ A_star ∧ 0 ∈ B_star ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ m - r₀ - s₀ →
        (β₁ - Real.sqrt ε₁) * (r : ℝ) ≤ ((A_star.filter (· < r)).card : ℝ)) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ m - r₀ - s₀ →
        (γ₁ - Real.sqrt ε₁) * (r : ℝ) ≤ ((B_star.filter (· < r)).card : ℝ)) ∧
      ((A_star + B_star).filter (· < m - r₀ - s₀)).card ≤
        ((A_tilde + B_tilde).filter (· < m)).card := by
  obtain ⟨r₀, _, hr0_bd, hr0_diff⟩ := exists_maximal_shift_single m hm A_tilde β₁ ε₁ hε₁ hA_pref
  obtain ⟨s₀, _, hs0_bd, hs0_diff⟩ := exists_maximal_shift_single m hm B_tilde γ₁ ε₁ hε₁ hB_pref
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrs_lt_R : ((r₀ + s₀ : ℕ) : ℝ) < (m : ℝ) := by
    push_cast
    nlinarith
  have hrs_lt : r₀ + s₀ < m := by exact_mod_cast hrs_lt_R
  set m' : ℕ := m - r₀ - s₀
  have hm'1 : 1 ≤ m' := by omega
  let A_star : Finset ℕ := (A_tilde.filter (fun a => r₀ ≤ a ∧ a < r₀ + m')).image (fun a => a - r₀)
  let B_star : Finset ℕ := (B_tilde.filter (fun b => s₀ ≤ b ∧ b < s₀ + m')).image (fun b => b - s₀)
  have hA_sub : ∀ a ∈ A_star, a < m' := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    have hx' := (Finset.mem_filter.mp hx).2
    omega
  have hB_sub : ∀ b ∈ B_star, b < m' := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
    have hx' := (Finset.mem_filter.mp hx).2
    omega
  have hA_star_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m' →
      (β₁ - Real.sqrt ε₁) * (r : ℝ) ≤ ((A_star.filter (· < r)).card : ℝ) := by
    intro r _ hrm'
    have h1 := hr0_diff r (by omega)
    have h2 := shifted_filter_card A_tilde r₀ m' r hrm'
    have h2R : ((A_star.filter (· < r)).card : ℝ) + ((A_tilde.filter (· < r₀)).card : ℝ) =
        ((A_tilde.filter (· < r₀ + r)).card : ℝ) := by exact_mod_cast h2
    linarith
  have hB_star_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m' →
      (γ₁ - Real.sqrt ε₁) * (r : ℝ) ≤ ((B_star.filter (· < r)).card : ℝ) := by
    intro r _ hrm'
    have h1 := hs0_diff r (by omega)
    have h2 := shifted_filter_card B_tilde s₀ m' r hrm'
    have h2R : ((B_star.filter (· < r)).card : ℝ) + ((B_tilde.filter (· < s₀)).card : ℝ) =
        ((B_tilde.filter (· < s₀ + r)).card : ℝ) := by exact_mod_cast h2
    linarith
  have h0A : 0 ∈ A_star := by
    have h1 := hA_star_pref 1 le_rfl hm'1
    push_cast at h1
    have hpos : (0 : ℝ) < ((A_star.filter (· < 1)).card : ℝ) := by linarith
    have hne : (A_star.filter (· < 1)).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hpos)
    rcases hne with ⟨x, hx⟩
    have hx' := Finset.mem_filter.mp hx
    have hx0 : x = 0 := by omega
    exact hx0 ▸ hx'.1
  have h0B : 0 ∈ B_star := by
    have h1 := hB_star_pref 1 le_rfl hm'1
    push_cast at h1
    have hpos : (0 : ℝ) < ((B_star.filter (· < 1)).card : ℝ) := by linarith
    have hne : (B_star.filter (· < 1)).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hpos)
    rcases hne with ⟨x, hx⟩
    have hx' := Finset.mem_filter.mp hx
    have hx0 : x = 0 := by omega
    exact hx0 ▸ hx'.1
  have hsum_card :
      ((A_star + B_star).filter (· < m')).card ≤ ((A_tilde + B_tilde).filter (· < m)).card := by
    refine Finset.card_le_card_of_injOn (fun z => z + r₀ + s₀) ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      rcases hz with ⟨hz_add, hz_lt⟩
      refine ⟨?_, by omega⟩
      rcases Finset.mem_add.mp hz_add with ⟨a', ha', b', hb', rfl⟩
      rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      exact Finset.mem_add.mpr ⟨a, ha'.1, b, hb'.1, by omega⟩
    · intro z1 _ z2 _ h
      dsimp only at h
      omega
  exact ⟨r₀, s₀, A_star, B_star, hr0_bd, hs0_bd, hm'1, hA_sub, hB_sub, h0A, h0B,
    hA_star_pref, hB_star_pref, hsum_card⟩

/-!
# Part 3a: Torus Distance, Bohr Sets, Volume Lower Bound, Doubling, and Regularity Radius

Finitistic Bohr-set geometry on `ZMod N` with zero compactness and zero logarithm dependencies.
-/

/-- Distance to the nearest integer on `ℝ / ℤ`. -/
noncomputable def torusDist (t : ℝ) : ℝ := |t - (round t : ℝ)|

lemma torusDist_nonneg (t : ℝ) : 0 ≤ torusDist t := abs_nonneg _

lemma torusDist_le_half (t : ℝ) : torusDist t ≤ 1 / 2 := abs_sub_round t

lemma torusDist_le_abs_sub_int (t : ℝ) (k : ℤ) : torusDist t ≤ |t - (k : ℝ)| := by
  by_cases h : k = round t
  · subst h; exact le_rfl
  · have hdiff : (1 : ℝ) ≤ |(round t : ℝ) - (k : ℝ)| := by
      have hne : round t - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have habs : (1 : ℤ) ≤ |round t - k| := Int.one_le_abs hne
      have habsR : (1 : ℝ) ≤ (|round t - k| : ℝ) := by exact_mod_cast habs
      simpa [Int.cast_abs, Int.cast_sub] using habsR
    have htri : |(round t : ℝ) - (k : ℝ)| ≤ |t - (round t : ℝ)| + |t - (k : ℝ)| := by
      have heq : (round t : ℝ) - (k : ℝ) = (t - (k : ℝ)) - (t - (round t : ℝ)) := by ring
      rw [heq]
      linarith [abs_sub (t - (k : ℝ)) (t - (round t : ℝ))]
    have hhalf := torusDist_le_half t
    dsimp only [torusDist] at hhalf ⊢
    linarith

lemma torusDist_zero : torusDist 0 = 0 := by
  have h := torusDist_le_abs_sub_int 0 0
  simp at h
  exact le_antisymm h (torusDist_nonneg 0)

lemma torusDist_add_int (t : ℝ) (k : ℤ) : torusDist (t + (k : ℝ)) = torusDist t := by
  apply le_antisymm
  · calc
      torusDist (t + (k : ℝ)) ≤ |t + (k : ℝ) - ((round t + k : ℤ) : ℝ)| :=
        torusDist_le_abs_sub_int _ _
      _ = torusDist t := by push_cast; ring_nf; rfl
  · calc
      torusDist t ≤ |t - ((round (t + (k : ℝ)) - k : ℤ) : ℝ)| :=
        torusDist_le_abs_sub_int _ _
      _ = torusDist (t + (k : ℝ)) := by push_cast; ring_nf; rfl

lemma torusDist_neg (t : ℝ) : torusDist (-t) = torusDist t := by
  apply le_antisymm
  · calc
      torusDist (-t) ≤ |-t - ((-round t : ℤ) : ℝ)| := torusDist_le_abs_sub_int _ _
      _ = torusDist t := by
        push_cast
        rw [show -t - -(round t : ℝ) = -(t - (round t : ℝ)) by ring, abs_neg]
        rfl
  · calc
      torusDist t ≤ |t - ((-round (-t) : ℤ) : ℝ)| := torusDist_le_abs_sub_int _ _
      _ = torusDist (-t) := by
        push_cast
        rw [show t - -(round (-t) : ℝ) = -(-t - (round (-t) : ℝ)) by ring, abs_neg]
        rfl

lemma torusDist_add_le (x y : ℝ) : torusDist (x + y) ≤ torusDist x + torusDist y := by
  calc
    torusDist (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
      torusDist_le_abs_sub_int _ _
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
    _ = torusDist x + torusDist y := rfl

lemma torusDist_sub_le (x y : ℝ) : torusDist (x - y) ≤ torusDist x + torusDist y := by
  rw [sub_eq_add_neg, ← torusDist_neg y]
  exact torusDist_add_le x (-y)

/-- Phase `(ξ.val * x.val) / N` in `ℝ` for characters on `ZMod N`. -/
noncomputable def phase (N : ℕ) (ξ x : ZMod N) : ℝ :=
  ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ)

lemma phase_zero_right (N : ℕ) (ξ : ZMod N) : phase N ξ 0 = 0 := by
  simp [phase]

lemma phase_add_sub_int (N : ℕ) [NeZero N] (ξ x y : ZMod N) :
    ∃ k : ℤ, phase N ξ (x + y) + (k : ℝ) = phase N ξ x + phase N ξ y := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hval : (x + y).val + N * ((x.val + y.val) / N) = x.val + y.val := by
    rw [ZMod.val_add]
    have hdm := Nat.mod_add_div (x.val + y.val) N
    linarith
  refine ⟨((ξ.val * ((x.val + y.val) / N) : ℕ) : ℤ), ?_⟩
  unfold phase
  have hmul :
      ((ξ.val * (x + y).val : ℕ) : ℝ) +
        ((ξ.val * ((x.val + y.val) / N) : ℕ) : ℝ) * (N : ℝ) =
      ((ξ.val * x.val : ℕ) : ℝ) + ((ξ.val * y.val : ℕ) : ℝ) := by
    have hnat : ξ.val * (x + y).val + ξ.val * ((x.val + y.val) / N) * N =
        ξ.val * x.val + ξ.val * y.val := by
      have : ξ.val * ((x + y).val + N * ((x.val + y.val) / N)) = ξ.val * (x.val + y.val) :=
        congrArg (ξ.val * ·) hval
      linarith
    exact_mod_cast hnat
  rw [Int.cast_natCast]
  field_simp [hN]
  linear_combination hmul

lemma torusDist_phase_add (N : ℕ) [NeZero N] (ξ x y : ZMod N) :
    torusDist (phase N ξ (x + y)) = torusDist (phase N ξ x + phase N ξ y) := by
  obtain ⟨k, hk⟩ := phase_add_sub_int N ξ x y
  rw [← hk, torusDist_add_int]

lemma torusDist_phase_neg (N : ℕ) [NeZero N] (ξ x : ZMod N) :
    torusDist (phase N ξ (-x)) = torusDist (phase N ξ x) := by
  have h := torusDist_phase_add N ξ (-x) x
  rw [neg_add_cancel, phase_zero_right, torusDist_zero] at h
  obtain ⟨k, hk⟩ := phase_add_sub_int N ξ (-x) x
  rw [neg_add_cancel, phase_zero_right, zero_add] at hk
  have hneg : phase N ξ (-x) = -phase N ξ x + (k : ℝ) := by linarith
  rw [hneg, torusDist_add_int, torusDist_neg]

lemma torusDist_phase_sub (N : ℕ) [NeZero N] (ξ x y : ZMod N) :
    torusDist (phase N ξ (x - y)) = torusDist (phase N ξ x - phase N ξ y) := by
  obtain ⟨k, hk⟩ := phase_add_sub_int N ξ (x - y) y
  rw [sub_add_cancel] at hk
  have h2 : phase N ξ (x - y) = (phase N ξ x - phase N ξ y) + (k : ℝ) := by linarith
  rw [h2, torusDist_add_int]

/-- Bohr set `B(Λ, ρ)` in `ZMod N`. -/
noncomputable def bohrSet {N : ℕ} [NeZero N] (Λ : Finset (ZMod N)) (ρ : ℝ) : Finset (ZMod N) :=
  Finset.univ.filter (fun x => ∀ ξ ∈ Λ, torusDist (phase N ξ x) ≤ ρ)

lemma zero_mem_bohrSet {N : ℕ} [NeZero N] (Λ : Finset (ZMod N)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : ZMod N) ∈ bohrSet Λ ρ := by
  simp [bohrSet, phase_zero_right, torusDist_zero, hρ]

lemma bohrSet_nonempty {N : ℕ} [NeZero N] (Λ : Finset (ZMod N)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (bohrSet Λ ρ).Nonempty := ⟨0, zero_mem_bohrSet Λ hρ⟩

lemma neg_mem_bohrSet {N : ℕ} [NeZero N] {Λ : Finset (ZMod N)} {ρ : ℝ} {x : ZMod N}
    (hx : x ∈ bohrSet Λ ρ) : -x ∈ bohrSet Λ ρ := by
  simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro ξ hξ
  rw [torusDist_phase_neg]
  exact hx ξ hξ

lemma add_mem_bohrSet {N : ℕ} [NeZero N] {Λ : Finset (ZMod N)} {ρ₁ ρ₂ : ℝ} {x y : ZMod N}
    (hx : x ∈ bohrSet Λ ρ₁) (hy : y ∈ bohrSet Λ ρ₂) : x + y ∈ bohrSet Λ (ρ₁ + ρ₂) := by
  simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  intro ξ hξ
  rw [torusDist_phase_add]
  exact le_trans (torusDist_add_le _ _) (add_le_add (hx ξ hξ) (hy ξ hξ))

lemma sub_mem_bohrSet {N : ℕ} [NeZero N] {Λ : Finset (ZMod N)} {ρ₁ ρ₂ : ℝ} {x y : ZMod N}
    (hx : x ∈ bohrSet Λ ρ₁) (hy : y ∈ bohrSet Λ ρ₂) : x - y ∈ bohrSet Λ (ρ₁ + ρ₂) := by
  rw [sub_eq_add_neg]
  exact add_mem_bohrSet hx (neg_mem_bohrSet hy)

lemma bohrSet_mono_radius {N : ℕ} [NeZero N] (Λ : Finset (ZMod N)) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    bohrSet Λ ρ₁ ⊆ bohrSet Λ ρ₂ := by
  intro x hx
  simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro ξ hξ
  exact le_trans (hx ξ hξ) h

lemma bohrSet_anti_freq {N : ℕ} [NeZero N] {Λ₁ Λ₂ : Finset (ZMod N)} (h : Λ₁ ⊆ Λ₂) (ρ : ℝ) :
    bohrSet Λ₂ ρ ⊆ bohrSet Λ₁ ρ := by
  intro x hx
  simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro ξ hξ
  exact hx ξ (h hξ)

/-- **Bohr-Set Volume Lower Bound** (cube pigeonhole on `(Λ → Fin ⌈1/ρ⌉₊)`). -/
theorem bohr_set_volume_lb {N : ℕ} [NeZero N] (Λ : Finset (ZMod N)) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (ρ / 2) ^ Λ.card ≤ ((bohrSet Λ ρ).card : ℝ) / (N : ℝ) := by
  set M : ℕ := ⌈1 / ρ⌉₊
  have h1ρ_ge1 : (1 : ℝ) ≤ 1 / ρ := (one_le_div hρ0).mpr hρ1
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos one_pos hρ0)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have h1M_le_ρ : 1 / (M : ℝ) ≤ ρ := by
    have hle : 1 / ρ ≤ (M : ℝ) := Nat.le_ceil (1 / ρ)
    rw [div_le_iff₀ hM_posR]
    have hmul := (div_le_iff₀ hρ0).mp hle
    linarith
  have hM_le_2ρ : (M : ℝ) ≤ 2 / ρ := by
    have hlt : (M : ℝ) < 1 / ρ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 / ρ = 1 / ρ + 1 / ρ := by ring
    linarith
  let cell : ZMod N → (Λ → Fin M) := fun x ξ =>
    ⟨⌊Int.fract (phase N ξ.1 x) * (M : ℝ)⌋₊, by
      have hf0 : 0 ≤ Int.fract (phase N ξ.1 x) := Int.fract_nonneg _
      have hf1 : Int.fract (phase N ξ.1 x) < 1 := Int.fract_lt_one _
      exact (Nat.floor_lt (mul_nonneg hf0 hM_posR.le)).mpr (by nlinarith)⟩
  have hcard_target : Fintype.card (Λ → Fin M) = M ^ Λ.card := by
    simp [Fintype.card_pi]
  have hsum_fibers :
      ∑ c : (Λ → Fin M), (Finset.univ.filter (fun x : ZMod N => cell x = c)).card = N := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := cell) (s := (Finset.univ : Finset (ZMod N))) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [ZMod.card] using hpart.symm
  have hfiber_le : ∀ c : (Λ → Fin M),
      (Finset.univ.filter (fun x : ZMod N => cell x = c)).card ≤ (bohrSet Λ ρ).card := by
    intro c
    set F := Finset.univ.filter (fun x : ZMod N => cell x = c)
    by_cases hF : F.Nonempty
    · obtain ⟨x₀, hx0⟩ := hF
      have hx0_eq : cell x₀ = c := (Finset.mem_filter.mp hx0).2
      refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
      · intro x hx
        have hx_eq : cell x = c := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_coe, bohrSet, Finset.mem_filter, Finset.mem_univ, true_and]
        intro ξ hξ
        have hcell_eq : (cell x ⟨ξ, hξ⟩).1 = (cell x₀ ⟨ξ, hξ⟩).1 := by
          rw [hx_eq, hx0_eq]
        dsimp only [cell] at hcell_eq
        set k : ℕ := ⌊Int.fract (phase N ξ x₀) * (M : ℝ)⌋₊
        have hx_lo : (k : ℝ) ≤ Int.fract (phase N ξ x) * (M : ℝ) := by
          rw [← hcell_eq]
          exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hM_posR.le)
        have hx_hi : Int.fract (phase N ξ x) * (M : ℝ) < (k : ℝ) + 1 := by
          rw [← hcell_eq]
          exact Nat.lt_floor_add_one _
        have hx0_lo : (k : ℝ) ≤ Int.fract (phase N ξ x₀) * (M : ℝ) :=
          Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hM_posR.le)
        have hx0_hi : Int.fract (phase N ξ x₀) * (M : ℝ) < (k : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hdiff_mul : |Int.fract (phase N ξ x) * (M : ℝ) - Int.fract (phase N ξ x₀) * (M : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        have hdiff : |Int.fract (phase N ξ x) - Int.fract (phase N ξ x₀)| ≤ 1 / (M : ℝ) := by
          rw [le_div_iff₀ hM_posR]
          have : |Int.fract (phase N ξ x) - Int.fract (phase N ξ x₀)| * (M : ℝ) =
              |Int.fract (phase N ξ x) * (M : ℝ) - Int.fract (phase N ξ x₀) * (M : ℝ)| := by
            rw [← abs_of_pos hM_posR, ← abs_mul, sub_mul, abs_of_pos hM_posR]
          linarith
        rw [torusDist_phase_sub]
        have htd : torusDist (phase N ξ x - phase N ξ x₀) ≤
            |Int.fract (phase N ξ x) - Int.fract (phase N ξ x₀)| := by
          have heq : Int.fract (phase N ξ x) - Int.fract (phase N ξ x₀) =
              (phase N ξ x - phase N ξ x₀) - ((⌊phase N ξ x⌋ - ⌊phase N ξ x₀⌋ : ℤ) : ℝ) := by
            simp only [Int.fract, Int.cast_sub]; ring
          rw [heq]
          exact torusDist_le_abs_sub_int _ _
        exact le_trans htd (le_trans hdiff h1M_le_ρ)
      · intro x1 _ x2 _ h
        dsimp only at h
        exact sub_left_inj.mp h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
      exact Nat.zero_le _
  have hN_le : N ≤ M ^ Λ.card * (bohrSet Λ ρ).card := by
    calc
      N = ∑ c : (Λ → Fin M), (Finset.univ.filter (fun x : ZMod N => cell x = c)).card :=
        hsum_fibers.symm
      _ ≤ ∑ _c : (Λ → Fin M), (bohrSet Λ ρ).card :=
        Finset.sum_le_sum (fun c _ => hfiber_le c)
      _ = M ^ Λ.card * (bohrSet Λ ρ).card := by
        rw [Finset.sum_const, Finset.card_univ, hcard_target, smul_eq_mul]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hρ2_le : ρ / 2 ≤ 1 / (M : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hM_posR]
    have hmul := (le_div_iff₀ hρ0).mp hM_le_2ρ
    linarith
  have hpow_le : (ρ / 2) ^ Λ.card ≤ (1 / (M : ℝ)) ^ Λ.card :=
    pow_le_pow_left₀ (by positivity) hρ2_le Λ.card
  have hN_leR : (N : ℝ) ≤ (M : ℝ) ^ Λ.card * ((bohrSet Λ ρ).card : ℝ) := by exact_mod_cast hN_le
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ Λ.card := pow_pos hM_posR _
  calc
    (ρ / 2) ^ Λ.card ≤ (1 / (M : ℝ)) ^ Λ.card := hpow_le
    _ = 1 / (M : ℝ) ^ Λ.card := by rw [one_div, inv_pow, one_div]
    _ ≤ ((bohrSet Λ ρ).card : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hMpow_pos hN_pos]
      linarith

/-- **Bohr-Set Doubling** (`|B(Λ, ρ)| ≤ 4^|Λ| |B(Λ, ρ/2)|`, valid for all `ρ > 0`). -/
theorem bohr_set_doubling {N : ℕ} [NeZero N] (Λ : Finset (ZMod N)) {ρ : ℝ} (_hρ : 0 < ρ) :
    ((bohrSet Λ ρ).card : ℝ) ≤ (4 : ℝ) ^ Λ.card * ((bohrSet Λ (ρ / 2)).card : ℝ) := by
  let bucket : ZMod N → (Λ → Fin 4) := fun x ξ =>
    let u := phase N ξ.1 x - (round (phase N ξ.1 x) : ℝ)
    if u < -ρ / 2 then ⟨0, by omega⟩
    else if u < 0 then ⟨1, by omega⟩
    else if u < ρ / 2 then ⟨2, by omega⟩
    else ⟨3, by omega⟩
  have hsum_fibers :
      ∑ c : (Λ → Fin 4), ((bohrSet Λ ρ).filter (fun x => bucket x = c)).card =
        (bohrSet Λ ρ).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := bucket) (s := bohrSet Λ ρ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    exact hpart.symm
  have hfiber_le : ∀ c : (Λ → Fin 4),
      ((bohrSet Λ ρ).filter (fun x => bucket x = c)).card ≤ (bohrSet Λ (ρ / 2)).card := by
    intro c
    set F := (bohrSet Λ ρ).filter (fun x => bucket x = c)
    by_cases hF : F.Nonempty
    · obtain ⟨x₀, hx0⟩ := hF
      have hx0_bohr : x₀ ∈ bohrSet Λ ρ := (Finset.mem_filter.mp hx0).1
      have hx0_eq : bucket x₀ = c := (Finset.mem_filter.mp hx0).2
      refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
      · intro x hx
        have hx_bohr : x ∈ bohrSet Λ ρ := (Finset.mem_filter.mp hx).1
        have hx_eq : bucket x = c := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_coe, bohrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx_bohr hx0_bohr ⊢
        intro ξ hξ
        have hux : |phase N ξ x - (round (phase N ξ x) : ℝ)| ≤ ρ := hx_bohr ξ hξ
        have huy : |phase N ξ x₀ - (round (phase N ξ x₀) : ℝ)| ≤ ρ := hx0_bohr ξ hξ
        have hbeq : (bucket x ⟨ξ, hξ⟩).1 = (bucket x₀ ⟨ξ, hξ⟩).1 := by
          rw [hx_eq, hx0_eq]
        set ux := phase N ξ x - (round (phase N ξ x) : ℝ)
        set uy := phase N ξ x₀ - (round (phase N ξ x₀) : ℝ)
        have hux_b := abs_le.mp hux
        have huy_b := abs_le.mp huy
        have hdiff : |ux - uy| ≤ ρ / 2 := by
          dsimp only [bucket] at hbeq
          change (if ux < -ρ / 2 then (⟨0, by omega⟩ : Fin 4)
            else if ux < 0 then ⟨1, by omega⟩
            else if ux < ρ / 2 then ⟨2, by omega⟩ else ⟨3, by omega⟩).1 =
            (if uy < -ρ / 2 then (⟨0, by omega⟩ : Fin 4)
            else if uy < 0 then ⟨1, by omega⟩
            else if uy < ρ / 2 then ⟨2, by omega⟩ else ⟨3, by omega⟩).1 at hbeq
          split_ifs at hbeq <;> simp only at hbeq <;> try omega
          all_goals rw [abs_le]; constructor <;> linarith
        rw [torusDist_phase_sub]
        have htd : torusDist (phase N ξ x - phase N ξ x₀) ≤ |ux - uy| := by
          have heq : ux - uy =
              (phase N ξ x - phase N ξ x₀) -
                ((round (phase N ξ x) - round (phase N ξ x₀) : ℤ) : ℝ) := by
            simp only [ux, uy, Int.cast_sub]; ring
          rw [heq]
          exact torusDist_le_abs_sub_int _ _
        exact le_trans htd hdiff
      · intro x1 _ x2 _ h
        dsimp only at h
        exact sub_left_inj.mp h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
      exact Nat.zero_le _
  have hcard_nat : (bohrSet Λ ρ).card ≤ 4 ^ Λ.card * (bohrSet Λ (ρ / 2)).card := by
    calc
      (bohrSet Λ ρ).card
          = ∑ c : (Λ → Fin 4), ((bohrSet Λ ρ).filter (fun x => bucket x = c)).card :=
            hsum_fibers.symm
      _ ≤ ∑ _c : (Λ → Fin 4), (bohrSet Λ (ρ / 2)).card :=
            Finset.sum_le_sum (fun c _ => hfiber_le c)
      _ = 4 ^ Λ.card * (bohrSet Λ (ρ / 2)).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
            simp
  exact_mod_cast hcard_nat

/-- Step ratio for deterministic Bohr regularity: `κ(K, ε'') = 1 / (8 * K * ⌈2 / ε''⌉₊)`. -/
noncomputable def bohrRegKappa (K : ℕ) (ε'' : ℝ) : ℝ :=
  1 / (8 * (K : ℝ) * (⌈2 / ε''⌉₊ : ℝ))

lemma bohrRegKappa_pos {K : ℕ} (hK : 1 ≤ K) {ε'' : ℝ} (hε : 0 < ε'') :
    0 < bohrRegKappa K ε'' := by
  unfold bohrRegKappa
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hLpos : (0 : ℝ) < (⌈2 / ε''⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos (by norm_num) hε)
  positivity

/-- **Bohr-Set Regularity Radius**:
For any `Λ` with `1 ≤ Λ.card`, `ρ > 0`, `ε'' > 0`, there exists `ρ' ∈ [ρ / 2, ρ]` such that
for `δ = bohrRegKappa Λ.card ε'' * ρ`, the enlarged/shrunk Bohr sets satisfy
`|B(Λ, ρ' + δ)| ≤ (1 + ε'' / 2) * |B(Λ, ρ' - δ)|`, and consequently for every `y ∈ B(Λ, δ)`,
the symmetric difference `|(B(Λ, ρ') \ (B(Λ, ρ') + y)) ∪ ((B(Λ, ρ') + y) \ B(Λ, ρ'))| ≤ ε'' * |B(Λ, ρ')|`. -/
theorem bohr_set_regularity_radius {N : ℕ} [NeZero N] (Λ : Finset (ZMod N))
    (hK : 1 ≤ Λ.card) {ρ ε'' : ℝ} (hρ : 0 < ρ) (hε : 0 < ε'') :
    ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧
      let δ := bohrRegKappa Λ.card ε'' * ρ
      (((bohrSet Λ (ρ' + δ)).card : ℝ) ≤ (1 + ε'' / 2) * ((bohrSet Λ (ρ' - δ)).card : ℝ)) ∧
      ∀ y ∈ bohrSet Λ δ,
        (((bohrSet Λ ρ' \ (bohrSet Λ ρ').image (· + y)) ∪
          ((bohrSet Λ ρ').image (· + y) \ bohrSet Λ ρ')).card : ℝ) ≤
          ε'' * ((bohrSet Λ ρ').card : ℝ) := by
  set K : ℕ := Λ.card
  set L : ℕ := ⌈2 / ε''⌉₊
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (div_pos (by norm_num) hε)
  set J : ℕ := 2 * K * L
  have hJ_pos : 1 ≤ J := by
    have : 1 ≤ K * L := Nat.mul_pos (by omega) (by omega)
    dsimp only [J]
    nlinarith
  have hJ_posR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  let t : ℕ → ℝ := fun j => 1 / 2 + (j : ℝ) / (2 * (J : ℝ))
  have ht0 : t 0 = 1 / 2 := by simp [t]
  have htJ : t J = 1 := by
    simp only [t]
    have hJne : (J : ℝ) ≠ 0 := hJ_posR.ne'
    field_simp [hJne]
    ring
  have hbern_L : (2 : ℝ) ≤ (1 + ε'' / 2) ^ L := by
    have h1 : 1 + (L : ℝ) * (ε'' / 2) ≤ (1 + ε'' / 2) ^ L :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε'' / 2) L
    have hL_ge : 2 / ε'' ≤ (L : ℝ) := Nat.le_ceil (2 / ε'')
    have hmul : 1 ≤ (L : ℝ) * (ε'' / 2) := by
      have := (div_le_iff₀ hε).mp hL_ge
      linarith
    linarith
  have hbern_J : (4 : ℝ) ^ K ≤ (1 + ε'' / 2) ^ J := by
    have hpow : ((2 : ℝ) ^ (2 * K)) ≤ ((1 + ε'' / 2) ^ L) ^ (2 * K) :=
      pow_le_pow_left₀ (by norm_num) hbern_L (2 * K)
    have h4 : (4 : ℝ) ^ K = (2 : ℝ) ^ (2 * K) := by
      rw [pow_mul]; norm_num
    have hexp : ((1 + ε'' / 2) ^ L) ^ (2 * K) = (1 + ε'' / 2) ^ J := by
      rw [← pow_mul, mul_comm L (2 * K)]
    linarith
  have hexists_j : ∃ j < J,
      ((bohrSet Λ (t (j + 1) * ρ)).card : ℝ) ≤
        (1 + ε'' / 2) * ((bohrSet Λ (t j * ρ)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hind : ∀ k : ℕ, k ≤ J →
        (1 + ε'' / 2) ^ k * ((bohrSet Λ (t 0 * ρ)).card : ℝ) ≤
          ((bohrSet Λ (t k * ρ)).card : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep := hall k (by omega)
        have hih := ih (by omega)
        have hpos : (0 : ℝ) < 1 + ε'' / 2 := by linarith
        have hmul : (1 + ε'' / 2) * ((1 + ε'' / 2) ^ k * ((bohrSet Λ (t 0 * ρ)).card : ℝ)) ≤
            (1 + ε'' / 2) * ((bohrSet Λ (t k * ρ)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hih hpos.le
        rw [pow_succ']
        linarith
    have hstrict : (1 + ε'' / 2) ^ J * ((bohrSet Λ (t 0 * ρ)).card : ℝ) <
        ((bohrSet Λ (t J * ρ)).card : ℝ) := by
      obtain ⟨j0, hj0⟩ : ∃ j0, J = j0 + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [hj0]
      have hih := hind j0 (by omega)
      have hstep := hall j0 (by omega)
      have hpos : (0 : ℝ) < 1 + ε'' / 2 := by linarith
      have hmul : (1 + ε'' / 2) * ((1 + ε'' / 2) ^ j0 * ((bohrSet Λ (t 0 * ρ)).card : ℝ)) ≤
          (1 + ε'' / 2) * ((bohrSet Λ (t j0 * ρ)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hih hpos.le
      rw [pow_succ']
      linarith
    rw [ht0, htJ, one_mul, show (1 / 2 : ℝ) * ρ = ρ / 2 by ring] at hstrict
    have hcard0_pos : (0 : ℝ) < ((bohrSet Λ (ρ / 2)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (bohrSet_nonempty Λ (by linarith))
    have hdbl := bohr_set_doubling Λ hρ
    have h4_le : (4 : ℝ) ^ K * ((bohrSet Λ (ρ / 2)).card : ℝ) ≤
        (1 + ε'' / 2) ^ J * ((bohrSet Λ (ρ / 2)).card : ℝ) :=
      mul_le_mul_of_nonneg_right hbern_J hcard0_pos.le
    linarith
  obtain ⟨j, hj_lt, hj_bd⟩ := hexists_j
  set δ : ℝ := bohrRegKappa K ε'' * ρ
  set ρ' : ℝ := (t j + t (j + 1)) / 2 * ρ
  have hδ_eq : δ = ρ / (4 * (J : ℝ)) := by
    simp only [δ, bohrRegKappa, J, K, L]
    push_cast
    ring
  have hsub_eq : ρ' - δ = t j * ρ := by
    rw [hδ_eq]
    simp only [ρ', t]
    push_cast
    have hJne : (J : ℝ) ≠ 0 := hJ_posR.ne'
    field_simp [hJne]
    ring
  have hadd_eq : ρ' + δ = t (j + 1) * ρ := by
    rw [hδ_eq]
    simp only [ρ', t]
    push_cast
    have hJne : (J : ℝ) ≠ 0 := hJ_posR.ne'
    field_simp [hJne]
    ring
  have hρ'_lo : ρ / 2 ≤ ρ' := by
    have hj_ge0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have ht_lo : 1 / 2 ≤ (t j + t (j + 1)) / 2 := by
      simp only [t]; push_cast
      have h1 : 0 ≤ (j : ℝ) / (2 * (J : ℝ)) := by positivity
      have h2 : 0 ≤ ((j : ℝ) + 1) / (2 * (J : ℝ)) := by positivity
      linarith
    nlinarith
  have hρ'_hi : ρ' ≤ ρ := by
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ J)
    have ht_hi : (t j + t (j + 1)) / 2 ≤ 1 := by
      simp only [t]
      have h1 : (j : ℝ) / (2 * (J : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast at hj1_le; linarith
      have h2 : ((j + 1 : ℕ) : ℝ) / (2 * (J : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    nlinarith
  have hbd_out : ((bohrSet Λ (ρ' + δ)).card : ℝ) ≤ (1 + ε'' / 2) * ((bohrSet Λ (ρ' - δ)).card : ℝ) := by
    rwa [hadd_eq, hsub_eq]
  refine ⟨ρ', hρ'_lo, hρ'_hi, hbd_out, ?_⟩
  intro y hy
  set B := bohrSet Λ ρ'
  set B_in := bohrSet Λ (ρ' - δ)
  set B_out := bohrSet Λ (ρ' + δ)
  have hδ_pos : 0 < δ := mul_pos (bohrRegKappa_pos hK hε) hρ
  have hBin_sub_B : B_in ⊆ B := bohrSet_mono_radius Λ (by linarith)
  have hB_sub_Bout : B ⊆ B_out := bohrSet_mono_radius Λ (by linarith)
  have hsym_sub : (B \ B.image (· + y)) ∪ (B.image (· + y) \ B) ⊆ B_out \ B_in := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at hx ⊢
    rcases hx with ⟨hxB, hxNotImg⟩ | ⟨⟨z, hzB, rfl⟩, hzyNotB⟩
    · refine ⟨hB_sub_Bout hxB, ?_⟩
      intro hxBin
      apply hxNotImg
      refine ⟨x - y, ?_, sub_add_cancel x y⟩
      have hsub := sub_mem_bohrSet hxBin hy
      have heq : (ρ' - δ) + δ = ρ' := by ring
      rwa [heq] at hsub
    · refine ⟨add_mem_bohrSet hzB hy, ?_⟩
      intro hzyBin
      exact hzyNotB (hBin_sub_B hzyBin)
  have hBin_sub_Bout : B_in ⊆ B_out := Finset.Subset.trans hBin_sub_B hB_sub_Bout
  have hcard_sdiff : ((B_out \ B_in).card : ℝ) = (B_out.card : ℝ) - (B_in.card : ℝ) := by
    have hnat : (B_out \ B_in).card = B_out.card - B_in.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBin_sub_Bout]
    have hle : B_in.card ≤ B_out.card := Finset.card_le_card hBin_sub_Bout
    rw [hnat]
    exact Nat.cast_sub hle
  have hcard_sym :
      (((B \ B.image (· + y)) ∪ (B.image (· + y) \ B)).card : ℝ) ≤ ((B_out \ B_in).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsym_sub
  have hBin_le_B : (B_in.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hBin_sub_B
  nlinarith

/-!
# Part 3b: Discrete Fourier Analysis on `ZMod N` and Positive-Definite Bohr Kernels

Self-contained additive characters, orthogonality, Plancherel identity, convolution
theorem, positive-definite symmetric Bohr kernels `μ_B = ν_B * ν_B`, and `L^1`/`L^2`
regularity estimates.
-/

/-- Uniform expectation on `ZMod N` for complex-valued functions. -/
noncomputable def avg {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ x : ZMod N, f x

/-- Uniform expectation on `ZMod N` for real-valued functions. -/
noncomputable def avgR {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ x : ZMod N, f x

lemma avg_ofReal {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    avg (fun x => (f x : ℂ)) = ((avgR f : ℝ) : ℂ) := by
  simp [avg, avgR]

lemma avgR_nonneg {N : ℕ} [NeZero N] {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avgR f := by
  unfold avgR
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg (fun x _ => hf x))

lemma avgR_mono {N : ℕ} [NeZero N] {f g : ZMod N → ℝ} (h : ∀ x, f x ≤ g x) :
    avgR f ≤ avgR g := by
  unfold avgR
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x))
    (inv_nonneg.mpr (Nat.cast_nonneg N))

lemma avgR_const {N : ℕ} [NeZero N] (c : ℝ) : avgR (N := N) (fun _ => c) = c := by
  unfold avgR
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]

lemma avgR_add {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) :
    avgR (fun x => f x + g x) = avgR f + avgR g := by
  simp [avgR, Finset.sum_add_distrib, mul_add]

lemma avgR_sub {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) :
    avgR (fun x => f x - g x) = avgR f - avgR g := by
  simp [avgR, Finset.sum_sub_distrib, mul_sub]

lemma avgR_const_mul {N : ℕ} [NeZero N] (c : ℝ) (f : ZMod N → ℝ) :
    avgR (fun x => c * f x) = c * avgR f := by
  simp only [avgR, ← Finset.mul_sum]; ring

lemma avgR_shift {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (a : ZMod N) :
    avgR (fun x => f (x + a)) = avgR f := by
  unfold avgR
  congr 1
  exact Equiv.sum_comp (Equiv.addRight a) f

lemma avgR_sub_shift {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (a : ZMod N) :
    avgR (fun x => f (x - a)) = avgR f := by
  have h := avgR_shift f (-a)
  simpa [sub_eq_add_neg] using h

lemma avgR_neg {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    avgR (fun x => f (-x)) = avgR f := by
  unfold avgR
  congr 1
  exact Equiv.sum_comp (Equiv.neg (ZMod N)) f

lemma avgR_swap {N : ℕ} [NeZero N] (f : ZMod N → ZMod N → ℝ) :
    avgR (fun x => avgR (fun y => f x y)) = avgR (fun y => avgR (fun x => f x y)) := by
  simp only [avgR, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Explicit additive character `e(ξ · x / N)` on `ZMod N`. -/
noncomputable def charG (N : ℕ) (ξ x : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (phase N ξ x : ℂ))

lemma charG_zero_right (N : ℕ) (ξ : ZMod N) : charG N ξ 0 = 1 := by
  simp [charG, phase]

lemma charG_zero_left (N : ℕ) (x : ZMod N) : charG N 0 x = 1 := by
  simp [charG, phase]

lemma charG_symm (N : ℕ) (ξ x : ZMod N) : charG N ξ x = charG N x ξ := by
  simp [charG, phase, mul_comm]

lemma charG_norm (N : ℕ) (ξ x : ZMod N) : ‖charG N ξ x‖ = 1 := by
  unfold charG
  have heq : (2 : ℂ) * Real.pi * Complex.I * (phase N ξ x : ℂ) =
      ((2 * Real.pi * phase N ξ x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma charG_add_right (N : ℕ) [NeZero N] (ξ x y : ZMod N) :
    charG N ξ (x + y) = charG N ξ x * charG N ξ y := by
  obtain ⟨k, hk⟩ := phase_add_sub_int N ξ x y
  unfold charG
  rw [← Complex.exp_add]
  have h1 : (2 : ℂ) * Real.pi * Complex.I * (phase N ξ x : ℂ) +
      2 * Real.pi * Complex.I * (phase N ξ y : ℂ) =
      2 * Real.pi * Complex.I * (phase N ξ (x + y) : ℂ) +
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkC : (phase N ξ (x + y) : ℂ) + (k : ℂ) = (phase N ξ x : ℂ) + (phase N ξ y : ℂ) := by
      exact_mod_cast hk
    linear_combination -(2 * Real.pi * Complex.I) * hkC
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma charG_add_left (N : ℕ) [NeZero N] (ξ ζ x : ZMod N) :
    charG N (ξ + ζ) x = charG N ξ x * charG N ζ x := by
  rw [charG_symm, charG_add_right, charG_symm N x ξ, charG_symm N x ζ]

lemma charG_conj (N : ℕ) (ξ x : ZMod N) :
    star (charG N ξ x) = Complex.exp (-(2 * Real.pi * Complex.I * (phase N ξ x : ℂ))) := by
  unfold charG
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

lemma charG_neg_right (N : ℕ) [NeZero N] (ξ x : ZMod N) :
    charG N ξ (-x) = star (charG N ξ x) := by
  have h := charG_add_right N ξ (-x) x
  rw [neg_add_cancel, charG_zero_right] at h
  have hmul : star (charG N ξ x) * charG N ξ x = 1 := by
    rw [charG_conj, charG, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hne : charG N ξ x ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (h.symm.trans hmul.symm)

lemma charG_sub_right (N : ℕ) [NeZero N] (ξ x y : ZMod N) :
    charG N ξ (x - y) = charG N ξ x * star (charG N ξ y) := by
  rw [sub_eq_add_neg, charG_add_right, charG_neg_right]

/-- Character orthogonality on `ZMod N`. -/
lemma sum_charG (N : ℕ) [NeZero N] (ξ : ZMod N) :
    ∑ x : ZMod N, charG N ξ x = if ξ = 0 then (N : ℂ) else 0 := by
  split_ifs with hξ
  · subst hξ
    simp [charG_zero_left, ZMod.card]
  · set S : ℂ := ∑ x : ZMod N, charG N ξ x
    have hshift : S = charG N ξ 1 * S := by
      calc
        S = ∑ x : ZMod N, charG N ξ (x + 1) :=
          (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (charG N ξ)).symm
        _ = ∑ x : ZMod N, charG N ξ 1 * charG N ξ x :=
          Finset.sum_congr rfl (fun x _ => by rw [charG_add_right, mul_comm])
        _ = charG N ξ 1 * S := by rw [← Finset.mul_sum]
    have hne1 : charG N ξ 1 ≠ 1 := by
      intro heq
      have hNge2 : 2 ≤ N := by
        by_contra hlt
        have hN1 : N = 1 := by have := NeZero.pos N; omega
        subst hN1
        exact hξ (Subsingleton.elim ξ 0)
      have : Fact (1 < N) := ⟨by omega⟩
      have h1val : (1 : ZMod N).val = 1 := ZMod.val_one N
      have hξpos : 0 < ξ.val := by
        by_contra h0
        have hval0 : ξ.val = 0 := by omega
        exact hξ ((ZMod.val_eq_zero ξ).mp hval0)
      have hξlt : ξ.val < N := ZMod.val_lt ξ
      unfold charG at heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hphase : (phase N ξ 1 : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        linear_combination hk
      have hphaseR : phase N ξ 1 = (k : ℝ) := by exact_mod_cast hphase
      have hgt0 : 0 < phase N ξ 1 := by
        unfold phase; rw [h1val, mul_one]
        have : (0 : ℝ) < (ξ.val : ℝ) := by exact_mod_cast hξpos
        have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
        positivity
      have hlt1 : phase N ξ 1 < 1 := by
        unfold phase; rw [h1val, mul_one]
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
        rw [div_lt_one hNpos]
        exact_mod_cast hξlt
      have hk_gt0 : (0 : ℝ) < (k : ℝ) := hphaseR ▸ hgt0
      have hk_lt1 : (k : ℝ) < 1 := hphaseR ▸ hlt1
      have hk_int0 : (0 : ℤ) < k := by exact_mod_cast hk_gt0
      have hk_int1 : k < 1 := by exact_mod_cast hk_lt1
      omega
    have hmul0 : (1 - charG N ξ 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- Discrete Fourier transform on `ZMod N`. -/
noncomputable def fhat {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (ξ : ZMod N) : ℂ :=
  avg (fun x => f x * star (charG N ξ x))

/-- Normalized convolution on `ZMod N` (complex-valued). -/
noncomputable def conv {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  avg (fun y => f y * g (x - y))

/-- Normalized convolution on `ZMod N` (real-valued). -/
noncomputable def convR {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  avgR (fun y => f y * g (x - y))

/-- Normalized `L^2` squared norm on `ZMod N` (complex-valued). -/
noncomputable def l2Sq {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℝ :=
  avgR (fun x => ‖f x‖ ^ 2)

/-- Normalized `L^2` squared norm on `ZMod N` (real-valued). -/
noncomputable def l2SqR {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  avgR (fun x => (f x) ^ 2)

lemma conv_ofReal {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) (x : ZMod N) :
    conv (fun y => (f y : ℂ)) (fun y => (g y : ℂ)) x = ((convR f g x : ℝ) : ℂ) := by
  simp [conv, convR, avg, avgR]

lemma l2Sq_ofReal {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    l2Sq (fun x => (f x : ℂ)) = l2SqR f := by
  simp [l2Sq, l2SqR, Complex.norm_real]

lemma convR_comm {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) (x : ZMod N) :
    convR f g x = convR g f x := by
  unfold convR avgR
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun y => ?_)
  simp [mul_comm]

lemma convR_assoc {N : ℕ} [NeZero N] (f g h : ZMod N → ℝ) (x : ZMod N) :
    convR (convR f g) h x = convR f (convR g h) x := by
  unfold convR
  have h1 : avgR (fun y => avgR (fun z => f z * g (y - z)) * h (x - y)) =
      avgR (fun z => f z * avgR (fun y => g (y - z) * h (x - y))) := by
    have hstep1 : ∀ y, avgR (fun z => f z * g (y - z)) * h (x - y) =
        avgR (fun z => f z * g (y - z) * h (x - y)) := by
      intro y
      simp only [avgR, Finset.sum_mul, mul_assoc]
    simp_rw [hstep1]
    rw [avgR_swap]
    congr 1; funext z
    simp only [avgR, ← Finset.mul_sum, mul_assoc]
    ring
  rw [h1]
  congr 1; funext z
  congr 1
  have hsh := avgR_shift (fun u => g u * h (x - z - u)) (-z)
  refine Eq.trans ?_ (avgR_shift (fun u => g u * h (x - z - u)) (-z))
  congr 1; funext y
  congr 1
  · ring_nf
  · congr 1; abel

lemma convR_nonneg {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod N) :
    0 ≤ convR f g x :=
  avgR_nonneg (fun y => mul_nonneg (hf y) (hg (x - y)))

lemma convR_le_one {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
    (hf : ∀ x, f x ≤ 1) (hg : ∀ x, 0 ≤ g x) (hg1 : avgR g = 1) (x : ZMod N) :
    convR f g x ≤ 1 := by
  calc
    convR f g x = avgR (fun y => f (x - y) * g y) := by
      rw [convR_comm]; unfold convR; congr 1; funext y; ring
    _ ≤ avgR (fun y => 1 * g y) := avgR_mono (fun y => mul_le_mul_of_nonneg_right (hf _) (hg y))
    _ = 1 := by simpa using hg1

lemma avgR_convR {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) :
    avgR (convR f g) = avgR f * avgR g := by
  unfold convR
  rw [avgR_swap]
  have hinner : ∀ y : ZMod N, avgR (fun x => f y * g (x - y)) = f y * avgR g := by
    intro y
    rw [avgR_const_mul, avgR_sub_shift]
  simp_rw [hinner]
  unfold avgR
  rw [← Finset.sum_mul]
  ring

lemma fhat_sub {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (ξ : ZMod N) :
    fhat (fun x => f x - g x) ξ = fhat f ξ - fhat g ξ := by
  simp only [fhat, avg, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Convolution theorem on `ZMod N`: `fhat (conv f g) ξ = fhat f ξ * fhat g ξ`. -/
lemma fhat_conv {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (ξ : ZMod N) :
    fhat (conv f g) ξ = fhat f ξ * fhat g ξ := by
  unfold fhat conv avg
  have h1 :
      ∑ x : ZMod N, ((N : ℂ)⁻¹ * ∑ y : ZMod N, f y * g (x - y)) * star (charG N ξ x) =
      (N : ℂ)⁻¹ * ∑ y : ZMod N, f y * star (charG N ξ y) *
        ∑ z : ZMod N, g z * star (charG N ξ z) := by
    have ha :
        ∑ x : ZMod N, ((N : ℂ)⁻¹ * ∑ y : ZMod N, f y * g (x - y)) * star (charG N ξ x) =
        (N : ℂ)⁻¹ * ∑ x : ZMod N, ∑ y : ZMod N, f y * g (x - y) * star (charG N ξ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [mul_assoc, Finset.sum_mul]
    rw [ha, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hb :
        ∑ x : ZMod N, f y * g (x - y) * star (charG N ξ x) =
        ∑ z : ZMod N, f y * g z * star (charG N ξ (z + y)) := by
      refine (Equiv.sum_comp (Equiv.addRight y) (fun x => f y * g (x - y) * star (charG N ξ x))).symm.trans ?_
      refine Finset.sum_congr rfl (fun z _ => ?_)
      change f y * g (z + y - y) * star (charG N ξ (z + y)) = f y * g z * star (charG N ξ (z + y))
      rw [add_sub_cancel_right]
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [charG_add_right, star_mul']
    ring
  rw [h1, ← Finset.sum_mul]
  ring

/-- **Plancherel Identity** on `ZMod N`: `∑ ξ, ‖fhat f ξ‖^2 = avgR (fun x => ‖f x‖^2)`. -/
theorem plancherel {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ ξ : ZMod N, ‖fhat f ξ‖ ^ 2 = l2Sq f := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hC :
      ∑ ξ : ZMod N, fhat f ξ * star (fhat f ξ) =
        ((N : ℂ)⁻¹) * ∑ x : ZMod N, f x * star (f x) := by
    calc
      ∑ ξ : ZMod N, fhat f ξ * star (fhat f ξ)
          = ∑ ξ : ZMod N,
              ((N : ℂ)⁻¹ * ∑ x : ZMod N, f x * star (charG N ξ x)) *
              ((N : ℂ)⁻¹ * ∑ y : ZMod N, star (f y) * charG N ξ y) := by
            refine Finset.sum_congr rfl (fun ξ _ => ?_)
            unfold fhat avg
            congr 1
            rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
            congr 1
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [map_mul, ← Complex.star_def, star_star]
      _ = ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
            ∑ x : ZMod N, ∑ y : ZMod N, f x * star (f y) *
              ∑ ξ : ZMod N, charG N ξ (y - x) := by
            have hstep : ∀ ξ : ZMod N,
                ((N : ℂ)⁻¹ * ∑ x : ZMod N, f x * star (charG N ξ x)) *
                ((N : ℂ)⁻¹ * ∑ y : ZMod N, star (f y) * charG N ξ y) =
                ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
                  ∑ x : ZMod N, ∑ y : ZMod N, f x * star (f y) * charG N ξ (y - x) := by
              intro ξ
              rw [show ((N : ℂ)⁻¹ * ∑ x, f x * star (charG N ξ x)) *
                  ((N : ℂ)⁻¹ * ∑ y, star (f y) * charG N ξ y) =
                  ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
                    ((∑ x, f x * star (charG N ξ x)) * (∑ y, star (f y) * charG N ξ y)) by ring]
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [charG_sub_right]
              ring
            simp_rw [hstep, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.mul_sum]
      _ = ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
            ∑ x : ZMod N, ∑ y : ZMod N, f x * star (f y) *
              (if y - x = 0 then (N : ℂ) else 0) := by
            congr 1; refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
            congr 1
            simp_rw [charG_symm N _ (y - x)]
            exact sum_charG N (y - x)
      _ = ((N : ℂ)⁻¹) * ∑ x : ZMod N, f x * star (f x) := by
            have hinner : ∀ x : ZMod N,
                ∑ y : ZMod N, f x * star (f y) * (if y - x = 0 then (N : ℂ) else 0) =
                  f x * star (f x) * (N : ℂ) := by
              intro x
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hyx
                have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
                simp [hne]
              · intro hx; exact absurd (Finset.mem_univ x) hx
            simp_rw [hinner, ← Finset.sum_mul]
            field_simp [hN]
  have hre := congrArg Complex.re hC
  have hmul_conj_re : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hreL : (∑ ξ : ZMod N, fhat f ξ * star (fhat f ξ)).re = ∑ ξ : ZMod N, ‖fhat f ξ‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun ξ _ => hmul_conj_re _)
  have hreR : (((N : ℂ)⁻¹) * ∑ x : ZMod N, f x * star (f x)).re = l2Sq f := by
    have hinv : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hinv, Complex.re_ofReal_mul, Complex.re_sum]
    unfold l2Sq avgR
    congr 1
    refine Finset.sum_congr rfl (fun x _ => hmul_conj_re _)
  linarith

/-- Normalized indicator density `ν_B(x) = (N / |B|) * 1_B(x)`. -/
noncomputable def bohrNu {N : ℕ} [NeZero N] (B : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  if x ∈ B then (N : ℝ) / (B.card : ℝ) else 0

/-- Positive-definite symmetric Bohr kernel `μ_B = ν_B * ν_B`. -/
noncomputable def bohrMu {N : ℕ} [NeZero N] (B : Finset (ZMod N)) : ZMod N → ℝ :=
  convR (bohrNu B) (bohrNu B)

lemma bohrNu_nonneg {N : ℕ} [NeZero N] (B : Finset (ZMod N)) (x : ZMod N) :
    0 ≤ bohrNu B x := by
  unfold bohrNu; split_ifs <;> positivity

lemma avgR_bohrNu {N : ℕ} [NeZero N] {B : Finset (ZMod N)} (hB : B.Nonempty) :
    avgR (bohrNu B) = 1 := by
  unfold avgR bohrNu
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hBne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hB).ne'
  field_simp [hN, hBne]

lemma bohrMu_nonneg {N : ℕ} [NeZero N] (B : Finset (ZMod N)) (x : ZMod N) :
    0 ≤ bohrMu B x :=
  convR_nonneg (bohrNu_nonneg B) (bohrNu_nonneg B) x

lemma avgR_bohrMu {N : ℕ} [NeZero N] {B : Finset (ZMod N)} (hB : B.Nonempty) :
    avgR (bohrMu B) = 1 := by
  rw [bohrMu, avgR_convR, avgR_bohrNu hB, mul_one]

lemma bohrMu_support_sub {N : ℕ} [NeZero N] {B : Finset (ZMod N)} {x : ZMod N}
    (hx : bohrMu B x ≠ 0) : ∃ y ∈ B, x - y ∈ B := by
  by_contra hall
  push Not at hall
  apply hx
  unfold bohrMu convR avgR
  have hzero : ∀ y : ZMod N, bohrNu B y * bohrNu B (x - y) = 0 := by
    intro y
    by_cases hy : y ∈ B
    · have hxy : x - y ∉ B := hall y hy
      simp [bohrNu, hy, hxy]
    · simp [bohrNu, hy]
  simp [hzero]

lemma fhat_bohrNu_real_and_bound {N : ℕ} [NeZero N] {B : Finset (ZMod N)}
    (hB : B.Nonempty) (hsym : ∀ x ∈ B, -x ∈ B) (ξ : ZMod N) :
    (fhat (fun x => (bohrNu B x : ℂ)) ξ).im = 0 ∧
      ‖fhat (fun x => (bohrNu B x : ℂ)) ξ‖ ≤ 1 := by
  have hstar : star (fhat (fun x => (bohrNu B x : ℂ)) ξ) =
      fhat (fun x => (bohrNu B x : ℂ)) ξ := by
    unfold fhat avg
    rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    congr 1
    refine (Equiv.sum_comp (Equiv.neg (ZMod N)) _).symm.trans ?_
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star]
    change (bohrNu B (-x) : ℂ) * charG N ξ (-x) = (bohrNu B x : ℂ) * star (charG N ξ x)
    have hnu : bohrNu B (-x) = bohrNu B x := by
      unfold bohrNu
      have hiff : -x ∈ B ↔ x ∈ B := ⟨fun h => by simpa using hsym (-x) h, hsym x⟩
      simp [hiff]
    rw [hnu, charG_neg_right]
  have him : (fhat (fun x => (bohrNu B x : ℂ)) ξ).im = 0 := by
    have h := congrArg Complex.im hstar
    simp at h
    linarith
  have hnorm : ‖fhat (fun x => (bohrNu B x : ℂ)) ξ‖ ≤ 1 := by
    unfold fhat avg
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (N : ℝ)⁻¹ * ‖∑ x : ZMod N, (bohrNu B x : ℂ) * star (charG N ξ x)‖
          ≤ (N : ℝ)⁻¹ * ∑ x : ZMod N, ‖(bohrNu B x : ℂ) * star (charG N ξ x)‖ := by
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = avgR (bohrNu B) := by
            unfold avgR
            congr 1; refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bohrNu_nonneg B x),
              norm_star, charG_norm, mul_one]
      _ = 1 := avgR_bohrNu hB
  exact ⟨him, hnorm⟩

/-- Fourier coefficients of `bohrMu B` lie in `[0, 1] ⊂ ℝ ⊂ ℂ`. -/
lemma fhat_bohrMu_real_unit {N : ℕ} [NeZero N] {B : Finset (ZMod N)}
    (hB : B.Nonempty) (hsym : ∀ x ∈ B, -x ∈ B) (ξ : ZMod N) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ fhat (fun x => (bohrMu B x : ℂ)) ξ = (t : ℂ) := by
  have hconv : fhat (fun x => (bohrMu B x : ℂ)) ξ =
      fhat (fun x => (bohrNu B x : ℂ)) ξ * fhat (fun x => (bohrNu B x : ℂ)) ξ := by
    have hfun : (fun x => (bohrMu B x : ℂ)) =
        conv (fun x => (bohrNu B x : ℂ)) (fun x => (bohrNu B x : ℂ)) := by
      funext x; exact (conv_ofReal _ _ x).symm
    rw [hfun, fhat_conv]
  obtain ⟨him, hnorm⟩ := fhat_bohrNu_real_and_bound hB hsym ξ
  set r : ℝ := (fhat (fun x => (bohrNu B x : ℂ)) ξ).re
  have hreq : fhat (fun x => (bohrNu B x : ℂ)) ξ = (r : ℂ) :=
    Complex.ext rfl (by simpa using him)
  refine ⟨r ^ 2, sq_nonneg r, ?_, ?_⟩
  · have hrabs : |r| ≤ 1 := by
      rw [hreq, Complex.norm_real] at hnorm
      exact hnorm
    have hsq : |r| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hrabs 2
    simpa [sq_abs] using hsq
  · rw [hconv, hreq]; push_cast; ring

/-- **Positive-Definite Contraction Energy Inequality**:
For any real function `u` and any symmetric nonempty Bohr set `B`,
`‖u - u * μ_B‖₂² ≤ ‖u‖₂² - ‖u * μ_B‖₂²`. -/
lemma l2_sub_conv_posdef_le {N : ℕ} [NeZero N] (u : ZMod N → ℝ)
    {B : Finset (ZMod N)} (hB : B.Nonempty) (hsym : ∀ x ∈ B, -x ∈ B) :
    l2SqR (fun x => u x - convR u (bohrMu B) x) ≤
      l2SqR u - l2SqR (convR u (bohrMu B)) := by
  rw [← l2Sq_ofReal, ← l2Sq_ofReal u, ← l2Sq_ofReal (convR u (bohrMu B))]
  rw [← plancherel, ← plancherel, ← plancherel, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun ξ _ => ?_)
  have hsub :
      fhat (fun x => ((u x - convR u (bohrMu B) x : ℝ) : ℂ)) ξ =
      fhat (fun x => (u x : ℂ)) ξ -
        fhat (fun x => (u x : ℂ)) ξ * fhat (fun x => (bohrMu B x : ℂ)) ξ := by
    have h1 : (fun x => ((u x - convR u (bohrMu B) x : ℝ) : ℂ)) =
        (fun x => (u x : ℂ) - conv (fun y => (u y : ℂ)) (fun y => (bohrMu B y : ℂ)) x) := by
      funext x; rw [conv_ofReal]; push_cast; ring
    rw [h1, fhat_sub, fhat_conv]
  have hconv_eq :
      fhat (fun x => (convR u (bohrMu B) x : ℂ)) ξ =
      fhat (fun x => (u x : ℂ)) ξ * fhat (fun x => (bohrMu B x : ℂ)) ξ := by
    have hfun : (fun x => (convR u (bohrMu B) x : ℂ)) =
        conv (fun y => (u y : ℂ)) (fun y => (bohrMu B y : ℂ)) := by
      funext x; exact (conv_ofReal _ _ x).symm
    rw [hfun, fhat_conv]
  obtain ⟨t, ht0, ht1, ht_eq⟩ := fhat_bohrMu_real_unit hB hsym ξ
  rw [hsub, hconv_eq, ht_eq]
  have hfactor : fhat (fun x => (u x : ℂ)) ξ - fhat (fun x => (u x : ℂ)) ξ * (t : ℂ) =
      fhat (fun x => (u x : ℂ)) ξ * (((1 - t : ℝ) : ℂ)) := by push_cast; ring
  rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t), Real.norm_of_nonneg ht0]
  have hineq : (1 - t) ^ 2 ≤ 1 - t ^ 2 := by nlinarith
  have hnn : 0 ≤ ‖fhat (fun x => (u x : ℂ)) ξ‖ ^ 2 := sq_nonneg _
  nlinarith [mul_pow ‖fhat (fun x => (u x : ℂ)) ξ‖ (1 - t) 2,
    mul_pow ‖fhat (fun x => (u x : ℂ)) ξ‖ t 2]

/-- Elementary complex phase bound: `‖exp(θ * I) - 1‖ ≤ |θ|`. -/
lemma norm_exp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.exp_mul_I]
    have hnormSq : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2 =
        (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.normSq_apply, hre, him]
      ring
    rw [hnormSq]
    have htrig : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      have h2 := Real.cos_two_mul' (θ / 2)
      have h3 := Real.sin_sq_add_cos_sq (θ / 2)
      have h2' : Real.cos θ = (Real.cos (θ / 2)) ^ 2 - (Real.sin (θ / 2)) ^ 2 := by
        simpa [show 2 * (θ / 2) = θ by ring] using h2
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := by
      set u := θ / 2
      by_cases hu1 : 1 ≤ |u|
      · exact le_trans (Real.abs_sin_le_one u) hu1
      · push Not at hu1
        by_cases hu0 : 0 ≤ u
        · have hu_le1 : u ≤ 1 := by rw [abs_of_nonneg hu0] at hu1; linarith
          have hpi : u ≤ Real.pi := le_trans hu_le1 (by linarith [Real.two_le_pi])
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 hpi), abs_of_nonneg hu0]
          exact Real.sin_le hu0
        · push Not at hu0
          have hneg0 : 0 ≤ -u := by linarith
          have hneg1 : -u ≤ 1 := by rw [abs_of_neg hu0] at hu1; linarith
          have hpi : -u ≤ Real.pi := le_trans hneg1 (by linarith [Real.two_le_pi])
          rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg0 hpi),
            abs_of_neg hu0]
          exact Real.sin_le hneg0
    have hsin_sq : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hsin 2
      simpa [sq_abs] using this
    rw [sq_abs]
    nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at h1

lemma norm_fhat_bohrMu_sub_one_le {N : ℕ} [NeZero N] {Λ : Finset (ZMod N)} {ρ' : ℝ}
    (hρ' : 0 ≤ ρ') {ξ : ZMod N} (hξ : ξ ∈ Λ) :
    ‖1 - fhat (fun x => (bohrMu (bohrSet Λ ρ') x : ℂ)) ξ‖ ≤ 4 * Real.pi * ρ' := by
  set B := bohrSet Λ ρ'
  have hB : B.Nonempty := bohrSet_nonempty Λ hρ'
  have hsym : ∀ x ∈ B, -x ∈ B := fun _ hx => neg_mem_bohrSet hx
  have hnu_diff : ‖1 - fhat (fun x => (bohrNu B x : ℂ)) ξ‖ ≤ 2 * Real.pi * ρ' := by
    have h1eq : (1 : ℂ) = avg (fun x => (bohrNu B x : ℂ)) := by
      rw [avg_ofReal, avgR_bohrNu hB]; simp
    have hdiff : (1 : ℂ) - fhat (fun x => (bohrNu B x : ℂ)) ξ =
        avg (fun x => (bohrNu B x : ℂ) * (1 - star (charG N ξ x))) := by
      conv_lhs => rw [h1eq]
      unfold fhat avg
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hdiff]
    unfold avg
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (N : ℝ)⁻¹ * ‖∑ x : ZMod N, (bohrNu B x : ℂ) * (1 - star (charG N ξ x))‖
          ≤ (N : ℝ)⁻¹ * ∑ x : ZMod N, ‖(bohrNu B x : ℂ) * (1 - star (charG N ξ x))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ x : ZMod N, bohrNu B x * (2 * Real.pi * ρ') := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (by positivity)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bohrNu_nonneg B x)]
            by_cases hxB : x ∈ B
            · refine mul_le_mul_of_nonneg_left ?_ (bohrNu_nonneg B x)
              have htd : torusDist (phase N ξ x) ≤ ρ' := (Finset.mem_filter.mp hxB).2 ξ hξ
              set d : ℝ := phase N ξ x - (round (phase N ξ x) : ℝ)
              have hd_abs : |d| ≤ ρ' := htd
              have hchar_d : charG N ξ x = Complex.exp (((2 * Real.pi * d : ℝ) : ℂ) * Complex.I) := by
                unfold charG
                have hph : (phase N ξ x : ℂ) = (d : ℂ) + ((round (phase N ξ x) : ℤ) : ℂ) := by
                  simp [d]
                rw [hph, mul_add, Complex.exp_add]
                have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((round (phase N ξ x) : ℤ) : ℂ)) = 1 := by
                  have : (2 : ℂ) * Real.pi * Complex.I * ((round (phase N ξ x) : ℤ) : ℂ) =
                      ((round (phase N ξ x) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
                  rw [this, Complex.exp_int_mul_two_pi_mul_I]
                rw [hexp1, mul_one]
                congr 1; push_cast; ring
              have hstar_norm : ‖(1 : ℂ) - star (charG N ξ x)‖ = ‖charG N ξ x - 1‖ := by
                rw [← norm_star, star_sub, star_one, star_involutive, norm_sub_rev]
              rw [hstar_norm, hchar_d]
              calc
                ‖Complex.exp (((2 * Real.pi * d : ℝ) : ℂ) * Complex.I) - 1‖
                    ≤ |2 * Real.pi * d| := norm_exp_mul_I_sub_one_le _
                _ = 2 * Real.pi * |d| := by
                      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
                _ ≤ 2 * Real.pi * ρ' := by
                      exact mul_le_mul_of_nonneg_left hd_abs (by positivity)
            · simp [bohrNu, hxB]
      _ = avgR (bohrNu B) * (2 * Real.pi * ρ') := by
            unfold avgR; rw [← Finset.sum_mul]; ring
      _ = 2 * Real.pi * ρ' := by rw [avgR_bohrNu hB, one_mul]
  have hconv : fhat (fun x => (bohrMu B x : ℂ)) ξ =
      fhat (fun x => (bohrNu B x : ℂ)) ξ * fhat (fun x => (bohrNu B x : ℂ)) ξ := by
    have hfun : (fun x => (bohrMu B x : ℂ)) =
        conv (fun x => (bohrNu B x : ℂ)) (fun x => (bohrNu B x : ℂ)) := by
      funext x; exact (conv_ofReal _ _ x).symm
    rw [hfun, fhat_conv]
  rw [hconv]
  have hfac : (1 : ℂ) - fhat (fun x => (bohrNu B x : ℂ)) ξ * fhat (fun x => (bohrNu B x : ℂ)) ξ =
      (1 - fhat (fun x => (bohrNu B x : ℂ)) ξ) * (1 + fhat (fun x => (bohrNu B x : ℂ)) ξ) := by ring
  rw [hfac, norm_mul]
  have hnorm_le1 := (fhat_bohrNu_real_and_bound hB hsym ξ).2
  have hadd_le2 : ‖(1 : ℂ) + fhat (fun x => (bohrNu B x : ℂ)) ξ‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) + fhat (fun x => (bohrNu B x : ℂ)) ξ‖
          ≤ ‖(1 : ℂ)‖ + ‖fhat (fun x => (bohrNu B x : ℂ)) ξ‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp [hnorm_le1]
      _ = 2 := by norm_num
  have hpi_nn : 0 ≤ 2 * Real.pi * ρ' := by positivity
  calc
    ‖1 - fhat (fun x => (bohrNu B x : ℂ)) ξ‖ * ‖1 + fhat (fun x => (bohrNu B x : ℂ)) ξ‖
        ≤ (2 * Real.pi * ρ') * 2 :=
          mul_le_mul hnu_diff hadd_le2 (norm_nonneg _) hpi_nn
    _ = 4 * Real.pi * ρ' := by ring

/-- `L^1` translation-invariance of `bohrNu B` from symmetric-difference bound. -/
lemma avgR_abs_bohrNu_sub_shift {N : ℕ} [NeZero N] {B : Finset (ZMod N)} (hB : B.Nonempty)
    (y : ZMod N) :
    avgR (fun x => |bohrNu B x - bohrNu B (x - y)|) =
      (((B \ B.image (· + y)) ∪ (B.image (· + y) \ B)).card : ℝ) / (B.card : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  set S := (B \ B.image (· + y)) ∪ (B.image (· + y) \ B)
  have hpt : ∀ x : ZMod N, |bohrNu B x - bohrNu B (x - y)| =
      if x ∈ S then (N : ℝ) / (B.card : ℝ) else 0 := by
    intro x
    have hmem_img : x ∈ B.image (· + y) ↔ x - y ∈ B := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨z, hzB, rfl⟩; simpa using hzB
      · intro h; exact ⟨x - y, h, sub_add_cancel x y⟩
    have hmemS : x ∈ S ↔ (x ∈ B ∧ x - y ∉ B) ∨ (x - y ∈ B ∧ x ∉ B) := by
      simp only [S, Finset.mem_union, Finset.mem_sdiff, hmem_img]
    by_cases hx1 : x ∈ B <;> by_cases hx2 : x - y ∈ B
    · have : x ∉ S := by rw [hmemS]; tauto
      simp [bohrNu, hx1, hx2, this]
    · have : x ∈ S := by rw [hmemS]; tauto
      simp [bohrNu, hx1, hx2, this, abs_of_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos N)) hBpos)]
    · have : x ∈ S := by rw [hmemS]; tauto
      simp [bohrNu, hx1, hx2, this, abs_neg, abs_of_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos N)) hBpos)]
    · have : x ∉ S := by rw [hmemS]; tauto
      simp [bohrNu, hx1, hx2, this]
  unfold avgR
  simp_rw [hpt]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp [hN, hBpos.ne']

/-- `L^1` translation-invariance of `bohrMu B = bohrNu B * bohrNu B`. -/
lemma avgR_abs_bohrMu_sub_shift_le {N : ℕ} [NeZero N] {B : Finset (ZMod N)} (hB : B.Nonempty)
    (y : ZMod N) :
    avgR (fun x => |bohrMu B x - bohrMu B (x - y)|) ≤
      avgR (fun x => |bohrNu B x - bohrNu B (x - y)|) := by
  have hpt : ∀ x : ZMod N,
      |bohrMu B x - bohrMu B (x - y)| ≤
        avgR (fun z => bohrNu B z * |bohrNu B (x - z) - bohrNu B (x - y - z)|) := by
    intro x
    have hsub : bohrMu B x - bohrMu B (x - y) =
        avgR (fun z => bohrNu B z * (bohrNu B (x - z) - bohrNu B (x - y - z))) := by
      unfold bohrMu convR
      rw [← avgR_sub]
      congr 1; funext z; ring
    rw [hsub]
    unfold avgR
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |∑ z : ZMod N, bohrNu B z * (bohrNu B (x - z) - bohrNu B (x - y - z))|
          ≤ ∑ z : ZMod N, |bohrNu B z * (bohrNu B (x - z) - bohrNu B (x - y - z))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : ZMod N, bohrNu B z * |bohrNu B (x - z) - bohrNu B (x - y - z)| := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [abs_mul, abs_of_nonneg (bohrNu_nonneg B z)]
  calc
    avgR (fun x => |bohrMu B x - bohrMu B (x - y)|)
        ≤ avgR (fun x => avgR (fun z => bohrNu B z * |bohrNu B (x - z) - bohrNu B (x - y - z)|)) :=
          avgR_mono hpt
    _ = avgR (fun z => bohrNu B z * avgR (fun x => |bohrNu B (x - z) - bohrNu B (x - y - z)|)) := by
          rw [avgR_swap]
          congr 1; funext z
          rw [avgR_const_mul]
    _ = avgR (fun z => bohrNu B z * avgR (fun x => |bohrNu B x - bohrNu B (x - y)|)) := by
          congr 1; funext z; congr 1
          have hsh := avgR_sub_shift (fun x => |bohrNu B x - bohrNu B (x - y)|) z
          refine Eq.trans ?_ hsh
          congr 1; funext x
          have hsub_eq : x - y - z = x - z - y := by abel
          rw [hsub_eq]
    _ = avgR (bohrNu B) * avgR (fun x => |bohrNu B x - bohrNu B (x - y)|) := by
          unfold avgR; rw [← Finset.sum_mul]; ring
    _ = avgR (fun x => |bohrNu B x - bohrNu B (x - y)|) := by rw [avgR_bohrNu hB, one_mul]

/-- Pointwise stability `|f * μ_B - (f * μ') * μ_B| ≤ ε''` whenever `‖f‖_∞ ≤ 1` and `μ'` is
supported inside a set of `ε''`-almost-periods of `μ_B`. -/
lemma abs_convR_sub_double_convR_le {N : ℕ} [NeZero N] (f μ μ' : ZMod N → ℝ) (ε'' : ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hμ'0 : ∀ y, 0 ≤ μ' y) (hμ'1 : avgR μ' = 1)
    (hper : ∀ y, μ' y ≠ 0 → avgR (fun z => |μ z - μ (z - y)|) ≤ ε'') (x : ZMod N) :
    |convR f μ x - convR (convR f μ') μ x| ≤ ε'' := by
  rw [convR_assoc]
  have hcomm : convR μ' μ = convR μ μ' := funext (convR_comm μ' μ)
  rw [hcomm]
  have hsub : convR f μ x - convR f (convR μ μ') x =
      avgR (fun z => f (x - z) * (μ z - convR μ μ' z)) := by
    rw [convR_comm f μ, convR_comm f (convR μ μ')]
    unfold convR
    rw [← avgR_sub]
    congr 1; funext z; ring
  rw [hsub]
  have h1 : |avgR (fun z => f (x - z) * (μ z - convR μ μ' z))| ≤
      avgR (fun z => |μ z - convR μ μ' z|) := by
    unfold avgR
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |∑ z : ZMod N, f (x - z) * (μ z - convR μ μ' z)|
          ≤ ∑ z : ZMod N, |f (x - z) * (μ z - convR μ μ' z)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : ZMod N, |μ z - convR μ μ' z| := by
            refine Finset.sum_le_sum (fun z _ => ?_)
            rw [abs_mul]
            nlinarith [hf (x - z), abs_nonneg (μ z - convR μ μ' z)]
  have h2 : ∀ z : ZMod N, |μ z - convR μ μ' z| ≤ avgR (fun y => μ' y * |μ z - μ (z - y)|) := by
    intro z
    have hdiff : μ z - convR μ μ' z = avgR (fun y => μ' y * (μ z - μ (z - y))) := by
      rw [convR_comm]
      unfold convR
      have hconst : μ z = avgR (fun y => μ' y * μ z) := by
        have := avgR_const_mul (μ z) μ'
        rw [hμ'1, mul_one] at this
        simpa [mul_comm] using this.symm
      conv_lhs => rw [hconst]
      rw [← avgR_sub]
      congr 1; funext y; ring
    rw [hdiff]
    unfold avgR
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |∑ y : ZMod N, μ' y * (μ z - μ (z - y))|
          ≤ ∑ y : ZMod N, |μ' y * (μ z - μ (z - y))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : ZMod N, μ' y * |μ z - μ (z - y)| := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [abs_mul, abs_of_nonneg (hμ'0 y)]
  calc
    |avgR (fun z => f (x - z) * (μ z - convR μ μ' z))|
        ≤ avgR (fun z => |μ z - convR μ μ' z|) := h1
    _ ≤ avgR (fun z => avgR (fun y => μ' y * |μ z - μ (z - y)|)) := avgR_mono h2
    _ = avgR (fun y => μ' y * avgR (fun z => |μ z - μ (z - y)|)) := by
          rw [avgR_swap]
          congr 1; funext y
          rw [avgR_const_mul]
    _ ≤ avgR (fun y => μ' y * ε'') := by
          refine avgR_mono (fun y => ?_)
          by_cases hy : μ' y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left (hper y hy) (hμ'0 y)
    _ = ε'' := by
          have := avgR_const_mul ε'' μ'
          rw [hμ'1, mul_one] at this
          simpa [mul_comm] using this

/-!
# Part 3c: Deterministic Two-Scale Bohr Energy Increment (`bohr_energy_increment_stop`)

Explicit parameter tower depending ONLY on `η ∈ (0, 1/4)`, independent of `m`, `S_D`, `S_V`,
together with the stopping-time energy increment theorem and `L^2` convolution approximation.
-/

noncomputable def bohrTau (η : ℝ) : ℝ := η
noncomputable def bohrDelta' (η : ℝ) : ℝ := η / 8
noncomputable def bohrEpsReg (η : ℝ) : ℝ := η ^ 2 / 128
noncomputable def bohrEps2 (η : ℝ) : ℝ := min (bohrTau η / 4) ((bohrEpsReg η) ^ 2 / 24)
noncomputable def bohrSmax (η : ℝ) : ℕ := ⌈8 / (bohrEpsReg η) ^ 2⌉₊

lemma bohrEpsReg_pos {η : ℝ} (hη : 0 < η) : 0 < bohrEpsReg η := by
  unfold bohrEpsReg; positivity

lemma bohrEps2_pos {η : ℝ} (hη : 0 < η) : 0 < bohrEps2 η := by
  unfold bohrEps2 bohrTau bohrEpsReg
  exact lt_min (by positivity) (by positivity)

lemma bohrEps2_le_tau_div_four (η : ℝ) : bohrEps2 η ≤ bohrTau η / 4 :=
  min_le_left _ _

lemma bohrEps2_le_epsReg_sq (η : ℝ) : bohrEps2 η ≤ (bohrEpsReg η) ^ 2 / 24 :=
  min_le_right _ _

lemma bohrEps2_le_one {η : ℝ} (hη : η < 1 / 4) : bohrEps2 η ≤ 1 := by
  have h1 := bohrEps2_le_tau_div_four η
  unfold bohrTau at h1
  linarith

lemma bohrSmax_pos {η : ℝ} (hη : 0 < η) : 1 ≤ bohrSmax η := by
  unfold bohrSmax
  have hreg := bohrEpsReg_pos hη
  exact Nat.ceil_pos.mpr (by positivity)

/-- Recursive `(K_s, ρ_s)` envelopes depending ONLY on `(η, s)`. -/
noncomputable def bohrParam (η : ℝ) : ℕ → ℕ × ℝ
  | 0 => (1, η / 16)
  | s + 1 =>
    let p := bohrParam η s
    let K := p.1
    let ρ := p.2
    let κ := bohrRegKappa K (bohrEps2 η)
    let c := (κ * ρ / 2) ^ K
    let θ := ((bohrTau η) ^ 2 / 16) * c
    let η_next := bohrDelta' η * θ / 4
    let K_next := K + 2 * ⌈1 / η_next ^ 2⌉₊
    let ρ_next := min (κ * ρ / 2) (bohrDelta' η * θ / (32 * Real.pi))
    (K_next, ρ_next)

noncomputable def bohrK (η : ℝ) (s : ℕ) : ℕ := (bohrParam η s).1
noncomputable def bohrRho (η : ℝ) (s : ℕ) : ℝ := (bohrParam η s).2
noncomputable def bohrKappaStep (η : ℝ) (s : ℕ) : ℝ := bohrRegKappa (bohrK η s) (bohrEps2 η)
noncomputable def bohrC (η : ℝ) (s : ℕ) : ℝ := (bohrKappaStep η s * bohrRho η s / 2) ^ (bohrK η s)
noncomputable def bohrThetaStep (η : ℝ) (s : ℕ) : ℝ := ((bohrTau η) ^ 2 / 16) * bohrC η s
noncomputable def bohrEtaNext (η : ℝ) (s : ℕ) : ℝ := bohrDelta' η * bohrThetaStep η s / 4

/-- Explicit uniform popularity threshold `θ(η) > 0` independent of `m`. -/
noncomputable def bohrTheta (η : ℝ) : ℝ := 2 * bohrThetaStep η (bohrSmax η)

lemma bohrRegKappa_le_eighth {K : ℕ} (hK : 1 ≤ K) {ε'' : ℝ} (hε : 0 < ε'') :
    bohrRegKappa K ε'' ≤ 1 / 8 := by
  unfold bohrRegKappa
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL1 : (1 : ℝ) ≤ (⌈2 / ε''⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos (by norm_num) hε)
  have hden : (8 : ℝ) ≤ 8 * (K : ℝ) * (⌈2 / ε''⌉₊ : ℝ) := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
  linarith

lemma bohrRegKappa_anti {K₁ K₂ : ℕ} (hK1 : 1 ≤ K₁) (hle : K₁ ≤ K₂) {ε'' : ℝ} (hε : 0 < ε'') :
    bohrRegKappa K₂ ε'' ≤ bohrRegKappa K₁ ε'' := by
  unfold bohrRegKappa
  have hLpos : (0 : ℝ) < (⌈2 / ε''⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos (by norm_num) hε)
  have hK1pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hK2pos : (0 : ℝ) < (K₂ : ℝ) := by exact_mod_cast (by omega : 0 < K₂)
  have hKleR : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma bohrParam_props {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∀ s : ℕ, 1 ≤ bohrK η s ∧ 0 < bohrRho η s ∧ bohrRho η s ≤ η / 16 := by
  intro s
  induction s with
  | zero =>
    refine ⟨le_rfl, ?_, le_rfl⟩
    simp only [bohrRho, bohrParam]; linarith
  | succ s ih =>
    rcases ih with ⟨hK, hρ0, hρhi⟩
    have hε2 := bohrEps2_pos hη0
    have hκ0 : 0 < bohrKappaStep η s := bohrRegKappa_pos hK hε2
    have hκ8 : bohrKappaStep η s ≤ 1 / 8 := bohrRegKappa_le_eighth hK hε2
    have hc0 : 0 < bohrC η s := by unfold bohrC; positivity
    have hθ0 : 0 < bohrThetaStep η s := by unfold bohrThetaStep bohrTau; positivity
    have hδ0 : 0 < bohrDelta' η := by unfold bohrDelta'; linarith
    refine ⟨?_, ?_, ?_⟩
    · change 1 ≤ bohrK η s + 2 * ⌈1 / (bohrEtaNext η s) ^ 2⌉₊
      omega
    · change 0 < min (bohrKappaStep η s * bohrRho η s / 2)
        (bohrDelta' η * bohrThetaStep η s / (32 * Real.pi))
      exact lt_min (by positivity) (div_pos (mul_pos hδ0 hθ0) (by positivity))
    · change min (bohrKappaStep η s * bohrRho η s / 2)
        (bohrDelta' η * bohrThetaStep η s / (32 * Real.pi)) ≤ η / 16
      exact le_trans (min_le_left _ _) (by nlinarith)

lemma bohrK_mono (η : ℝ) (s : ℕ) : bohrK η s ≤ bohrK η (s + 1) := by
  change bohrK η s ≤ bohrK η s + 2 * ⌈1 / (bohrEtaNext η s) ^ 2⌉₊
  omega

lemma bohrRho_succ_le_half_kappa (η : ℝ) (s : ℕ) :
    bohrRho η (s + 1) ≤ bohrKappaStep η s * bohrRho η s / 2 :=
  min_le_left _ _

lemma bohrRho_succ_le_pi_bound (η : ℝ) (s : ℕ) :
    bohrRho η (s + 1) ≤ bohrDelta' η * bohrThetaStep η s / (32 * Real.pi) :=
  min_le_right _ _

lemma bohrThetaStep_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) (s : ℕ) :
    0 < bohrThetaStep η s := by
  rcases bohrParam_props hη0 hη1 s with ⟨hK, hρ0, _⟩
  have hκ0 : 0 < bohrKappaStep η s := bohrRegKappa_pos hK (bohrEps2_pos hη0)
  unfold bohrThetaStep bohrTau bohrC
  positivity

lemma bohrTheta_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) : 0 < bohrTheta η := by
  unfold bohrTheta
  linarith [bohrThetaStep_pos hη0 hη1 (bohrSmax η)]

lemma bohrThetaStep_anti {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → bohrThetaStep η s₂ ≤ bohrThetaStep η s₁ := by
  have hstep : ∀ s : ℕ, bohrThetaStep η (s + 1) ≤ bohrThetaStep η s := by
    intro s
    rcases bohrParam_props hη0 hη1 s with ⟨hKs, hρs0, hρshi⟩
    rcases bohrParam_props hη0 hη1 (s + 1) with ⟨hKs1, hρs10, _⟩
    have hε2 := bohrEps2_pos hη0
    have hκs0 : 0 < bohrKappaStep η s := bohrRegKappa_pos hKs hε2
    have hκs8 : bohrKappaStep η s ≤ 1 / 8 := bohrRegKappa_le_eighth hKs hε2
    have hκs10 : 0 < bohrKappaStep η (s + 1) := bohrRegKappa_pos hKs1 hε2
    have hκ_le : bohrKappaStep η (s + 1) ≤ bohrKappaStep η s :=
      bohrRegKappa_anti hKs (bohrK_mono η s) hε2
    have hρ_le : bohrRho η (s + 1) ≤ bohrRho η s :=
      le_trans (bohrRho_succ_le_half_kappa η s) (by nlinarith)
    have hbase_le : bohrKappaStep η (s + 1) * bohrRho η (s + 1) / 2 ≤
        bohrKappaStep η s * bohrRho η s / 2 := by
      nlinarith
    have hbase_le1 : bohrKappaStep η s * bohrRho η s / 2 ≤ 1 := by nlinarith
    have hc_le : bohrC η (s + 1) ≤ bohrC η s := by
      unfold bohrC
      calc
        (bohrKappaStep η (s + 1) * bohrRho η (s + 1) / 2) ^ bohrK η (s + 1)
            ≤ (bohrKappaStep η s * bohrRho η s / 2) ^ bohrK η (s + 1) :=
              pow_le_pow_left₀ (by positivity) hbase_le _
        _ ≤ (bohrKappaStep η s * bohrRho η s / 2) ^ bohrK η s :=
              pow_le_pow_of_le_one (by positivity) hbase_le1 (bohrK_mono η s)
    unfold bohrThetaStep bohrTau
    nlinarith [sq_nonneg η]
  intro s₁ s₂ hle
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (hstep _) ih

lemma bohrTheta_le_two_step {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) {s : ℕ}
    (hs : s ≤ bohrSmax η) : bohrTheta η ≤ 2 * bohrThetaStep η s := by
  unfold bohrTheta
  linarith [bohrThetaStep_anti hη0 hη1 s (bohrSmax η) hs]

/-- A single regular Bohr stage on `ZMod N`. -/
structure BohrStage {N : ℕ} [NeZero N] (η : ℝ) (s : ℕ) where
  Λ : Finset (ZMod N)
  h1_mem : (1 : ZMod N) ∈ Λ
  hK_le : Λ.card ≤ bohrK η s
  ρ' : ℝ
  hρ'_lo : bohrRho η s / 2 ≤ ρ'
  hρ'_hi : ρ' ≤ bohrRho η s
  hreg : ∀ y ∈ bohrSet Λ (bohrKappaStep η s * bohrRho η s),
    (((bohrSet Λ ρ' \ (bohrSet Λ ρ').image (· + y)) ∪
      ((bohrSet Λ ρ').image (· + y) \ bohrSet Λ ρ')).card : ℝ) ≤
      bohrEps2 η * ((bohrSet Λ ρ').card : ℝ)

private lemma large_spectrum_card_le {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {t : ℝ} (ht : 0 < t) :
    (Finset.univ.filter (fun ξ : ZMod N => t ≤ ‖fhat (fun x => (f x : ℂ)) ξ‖)).card ≤
      ⌈1 / t ^ 2⌉₊ := by
  set S := Finset.univ.filter (fun ξ : ZMod N => t ≤ ‖fhat (fun x => (f x : ℂ)) ξ‖)
  have hsum : (S.card : ℝ) * t ^ 2 ≤ 1 := by
    calc
      (S.card : ℝ) * t ^ 2 = ∑ _ξ ∈ S, t ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ ∈ S, ‖fhat (fun x => (f x : ℂ)) ξ‖ ^ 2 := by
        refine Finset.sum_le_sum (fun ξ hξ => ?_)
        exact pow_le_pow_left₀ ht.le (Finset.mem_filter.mp hξ).2 2
      _ ≤ ∑ ξ : ZMod N, ‖fhat (fun x => (f x : ℂ)) ξ‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ = l2SqR f := by rw [plancherel, l2Sq_ofReal]
      _ ≤ avgR (N := N) (fun _ => (1 : ℝ)) := by
        unfold l2SqR
        refine avgR_mono (fun x => ?_)
        nlinarith [hf0 x, hf1 x]
      _ = 1 := avgR_const 1
  have hle : (S.card : ℝ) ≤ 1 / t ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht)]
    exact hsum
  exact_mod_cast le_trans hle (Nat.le_ceil (1 / t ^ 2))

private noncomputable def buildBohrStage {N : ℕ} [NeZero N] {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (fA fB : ZMod N → ℝ) (hfA0 : ∀ x, 0 ≤ fA x) (hfA1 : ∀ x, fA x ≤ 1)
    (hfB0 : ∀ x, 0 ≤ fB x) (hfB1 : ∀ x, fB x ≤ 1) :
    (s : ℕ) → BohrStage (N := N) η s
  | 0 =>
    let Λ₀ : Finset (ZMod N) := {(1 : ZMod N)}
    have hK1 : 1 ≤ Λ₀.card := by simp [Λ₀]
    have hρ0 : 0 < bohrRho η 0 := (bohrParam_props hη0 hη1 0).2.1
    have hex := bohr_set_regularity_radius Λ₀ hK1 hρ0 (bohrEps2_pos hη0)
    { Λ := Λ₀
      h1_mem := by simp [Λ₀]
      hK_le := by simp [Λ₀, bohrK, bohrParam]
      ρ' := Classical.choose hex
      hρ'_lo := (Classical.choose_spec hex).1
      hρ'_hi := (Classical.choose_spec hex).2.1
      hreg := by
        have hspec := (Classical.choose_spec hex).2.2.2
        have hkeq : bohrKappaStep η 0 = bohrRegKappa Λ₀.card (bohrEps2 η) := by
          simp [bohrKappaStep, bohrK, bohrParam, Λ₀]
        rw [hkeq]
        exact hspec }
  | s + 1 =>
    let prev := buildBohrStage hη0 hη1 fA fB hfA0 hfA1 hfB0 hfB1 s
    let η_next := bohrEtaNext η s
    let specA := Finset.univ.filter (fun ξ : ZMod N => η_next ≤ ‖fhat (fun x => (fA x : ℂ)) ξ‖)
    let specB := Finset.univ.filter (fun ξ : ZMod N => η_next ≤ ‖fhat (fun x => (fB x : ℂ)) ξ‖)
    let Λ₁ : Finset (ZMod N) := prev.Λ ∪ specA ∪ specB
    have h1_mem : (1 : ZMod N) ∈ Λ₁ :=
      Finset.mem_union_left _ (Finset.mem_union_left _ prev.h1_mem)
    have hK1 : 1 ≤ Λ₁.card := Finset.card_pos.mpr ⟨1, h1_mem⟩
    have hη_next_pos : 0 < η_next := by
      unfold η_next bohrEtaNext bohrDelta'
      have := bohrThetaStep_pos hη0 hη1 s
      positivity
    have hK_le : Λ₁.card ≤ bohrK η (s + 1) := by
      have hcardA := large_spectrum_card_le fA hfA0 hfA1 hη_next_pos
      have hcardB := large_spectrum_card_le fB hfB0 hfB1 hη_next_pos
      have hu1 : (prev.Λ ∪ specA ∪ specB).card ≤ (prev.Λ ∪ specA).card + specB.card :=
        Finset.card_union_le _ _
      have hu2 : (prev.Λ ∪ specA).card ≤ prev.Λ.card + specA.card :=
        Finset.card_union_le _ _
      have hprev := prev.hK_le
      change Λ₁.card ≤ bohrK η s + 2 * ⌈1 / η_next ^ 2⌉₊
      dsimp only [Λ₁, specA, specB] at hu1 hu2 ⊢
      omega
    have hρ1 : 0 < bohrRho η (s + 1) := (bohrParam_props hη0 hη1 (s + 1)).2.1
    have hex := bohr_set_regularity_radius Λ₁ hK1 hρ1 (bohrEps2_pos hη0)
    { Λ := Λ₁
      h1_mem := h1_mem
      hK_le := hK_le
      ρ' := Classical.choose hex
      hρ'_lo := (Classical.choose_spec hex).1
      hρ'_hi := (Classical.choose_spec hex).2.1
      hreg := by
        intro y hy
        have hκ_le : bohrKappaStep η (s + 1) ≤ bohrRegKappa Λ₁.card (bohrEps2 η) :=
          bohrRegKappa_anti hK1 hK_le (bohrEps2_pos hη0)
        have hsub : bohrSet Λ₁ (bohrKappaStep η (s + 1) * bohrRho η (s + 1)) ⊆
            bohrSet Λ₁ (bohrRegKappa Λ₁.card (bohrEps2 η) * bohrRho η (s + 1)) :=
          bohrSet_mono_radius Λ₁ (mul_le_mul_of_nonneg_right hκ_le hρ1.le)
        exact (Classical.choose_spec hex).2.2.2 y (hsub hy) }

private lemma buildBohrStage_freq_sub {N : ℕ} [NeZero N] {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (fA fB : ZMod N → ℝ) (hfA0 : ∀ x, 0 ≤ fA x) (hfA1 : ∀ x, fA x ≤ 1)
    (hfB0 : ∀ x, 0 ≤ fB x) (hfB1 : ∀ x, fB x ≤ 1) (s : ℕ) :
    (buildBohrStage hη0 hη1 fA fB hfA0 hfA1 hfB0 hfB1 s).Λ ⊆
      (buildBohrStage hη0 hη1 fA fB hfA0 hfA1 hfB0 hfB1 (s + 1)).Λ := by
  intro ξ hξ
  change ξ ∈ (buildBohrStage hη0 hη1 fA fB hfA0 hfA1 hfB0 hfB1 s).Λ ∪ _ ∪ _
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hξ)

private lemma buildBohrStage_specB_sub {N : ℕ} [NeZero N] {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (fA fB : ZMod N → ℝ) (hfA0 : ∀ x, 0 ≤ fA x) (hfA1 : ∀ x, fA x ≤ 1)
    (hfB0 : ∀ x, 0 ≤ fB x) (hfB1 : ∀ x, fB x ≤ 1) (s : ℕ) (ξ : ZMod N)
    (hξ : bohrEtaNext η s ≤ ‖fhat (fun x => (fB x : ℂ)) ξ‖) :
    ξ ∈ (buildBohrStage hη0 hη1 fA fB hfA0 hfA1 hfB0 hfB1 (s + 1)).Λ := by
  change ξ ∈ _ ∪ _ ∪ Finset.univ.filter (fun ζ : ZMod N => bohrEtaNext η s ≤ ‖fhat (fun x => (fB x : ℂ)) ζ‖)
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ⟩)

/-- **Bohr-Set Energy Increment Stopping Theorem**:
Produces a stage `s < bohrSmax η` with nested regular Bohr sets `B_s, W'_s, B_{s+1}` such that:
1. `‖u_{s+1} - u_s‖₂² ≤ ε_reg²` and `‖v_{s+1} - v_s‖₂² ≤ ε_reg²`;
2. `L^2` convolution error `‖(fA * fB) - (u_{s+1} * v_{s+1})‖₂² ≤ (δ' * θ_s)²`;
3. `|W'_s| / N ≥ bohrC η s` and `W'_s` is symmetric, with `ε''`-regularity for `bohrMu B_s`;
4. `bohrMu B_s` is supported inside `bohrSet {1} (η / 8)` (prefix-preserving!). -/
theorem bohr_energy_increment_stop {N : ℕ} [NeZero N] {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (fA fB : ZMod N → ℝ) (hfA0 : ∀ x, 0 ≤ fA x) (hfA1 : ∀ x, fA x ≤ 1)
    (hfB0 : ∀ x, 0 ≤ fB x) (hfB1 : ∀ x, fB x ≤ 1) :
    ∃ (s : ℕ) (B_s W'_s B_s1 : Finset (ZMod N)),
      s < bohrSmax η ∧
      B_s.Nonempty ∧ W'_s.Nonempty ∧ B_s1.Nonempty ∧
      (∀ y ∈ W'_s, -y ∈ W'_s) ∧
      bohrC η s ≤ (W'_s.card : ℝ) / (N : ℝ) ∧
      (∀ y ∈ W'_s, avgR (fun x => |bohrMu B_s x - bohrMu B_s (x - y)|) ≤ bohrEps2 η) ∧
      (∀ w : ZMod N, bohrMu B_s w ≠ 0 → w ∈ bohrSet ({(1 : ZMod N)} : Finset (ZMod N)) (η / 8)) ∧
      l2SqR (fun x => convR fA (bohrMu B_s1) x - convR fA (bohrMu B_s) x) ≤ (bohrEpsReg η) ^ 2 ∧
      l2SqR (fun x => convR fB (bohrMu B_s1) x - convR fB (bohrMu B_s) x) ≤ (bohrEpsReg η) ^ 2 ∧
      l2SqR (fun x => convR fA fB x -
        convR (convR fA (bohrMu B_s1)) (convR fB (bohrMu B_s1)) x) ≤
        (bohrDelta' η * bohrThetaStep η s) ^ 2 := by
  let st := buildBohrStage hη0 hη1 fA fB hfA0 hfA1 hfB0 hfB1
  let B : ℕ → Finset (ZMod N) := fun s => bohrSet (st s).Λ (st s).ρ'
  let W' : ℕ → Finset (ZMod N) := fun s => bohrSet (st s).Λ (bohrKappaStep η s * bohrRho η s)
  let u : ℕ → ZMod N → ℝ := fun s => convR fA (bohrMu (B s))
  let v : ℕ → ZMod N → ℝ := fun s => convR fB (bohrMu (B s))
  have hρ'_pos : ∀ s, 0 < (st s).ρ' := fun s =>
    lt_of_lt_of_le (half_pos (bohrParam_props hη0 hη1 s).2.1) (st s).hρ'_lo
  have hB_ne : ∀ s, (B s).Nonempty := fun s => bohrSet_nonempty _ (hρ'_pos s).le
  have hB_sym : ∀ s, ∀ x ∈ B s, -x ∈ B s := fun _ _ hx => neg_mem_bohrSet hx
  have hW_ne : ∀ s, (W' s).Nonempty := fun s => by
    have hK := (bohrParam_props hη0 hη1 s).1
    have hρ := (bohrParam_props hη0 hη1 s).2.1
    have hκ := bohrRegKappa_pos hK (bohrEps2_pos hη0)
    exact bohrSet_nonempty _ (mul_nonneg hκ.le hρ.le)
  have hW_reg_mu : ∀ s, ∀ y ∈ W' s, avgR (fun x => |bohrMu (B s) x - bohrMu (B s) (x - y)|) ≤ bohrEps2 η := by
    intro s y hy
    have h1 := avgR_abs_bohrMu_sub_shift_le (hB_ne s) y
    rw [avgR_abs_bohrNu_sub_shift (hB_ne s) y] at h1
    have h2 := (st s).hreg y hy
    have hBpos : (0 : ℝ) < ((B s).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hB_ne s))
    have h3 : (((B s \ (B s).image (· + y)) ∪ ((B s).image (· + y) \ B s)).card : ℝ) / ((B s).card : ℝ) ≤
        bohrEps2 η := (div_le_iff₀ hBpos).mpr h2
    exact le_trans h1 h3
  have hsupp_in_W : ∀ s, ∀ y : ZMod N, bohrMu (B (s + 1)) y ≠ 0 → y ∈ W' s := by
    intro s y hy
    obtain ⟨z, hz1, hz2⟩ := bohrMu_support_sub hy
    have hsum : z + (y - z) ∈ bohrSet (st (s + 1)).Λ ((st (s + 1)).ρ' + (st (s + 1)).ρ') :=
      add_mem_bohrSet hz1 hz2
    rw [add_sub_cancel] at hsum
    have hrad : (st (s + 1)).ρ' + (st (s + 1)).ρ' ≤ bohrKappaStep η s * bohrRho η s := by
      have hhi := (st (s + 1)).hρ'_hi
      have hle := bohrRho_succ_le_half_kappa η s
      linarith
    have h1 := bohrSet_mono_radius (st (s + 1)).Λ hrad hsum
    exact bohrSet_anti_freq (buildBohrStage_freq_sub hη0 hη1 fA fB hfA0 hfA1 hfB0 hfB1 s) _ h1
  have hstep_energy : ∀ (f : ZMod N → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      ∀ s : ℕ, l2SqR (fun x => convR f (bohrMu (B (s + 1))) x - convR f (bohrMu (B s)) x) ≤
        2 * (l2SqR (convR f (bohrMu (B (s + 1)))) - l2SqR (convR f (bohrMu (B s)))) +
          6 * bohrEps2 η := by
    intro f hf0 hf1 s
    set us := convR f (bohrMu (B s))
    set us1 := convR f (bohrMu (B (s + 1)))
    set w := convR us1 (bohrMu (B s))
    have hpt : ∀ x, |us x - w x| ≤ bohrEps2 η := fun x =>
      abs_convR_sub_double_convR_le f (bohrMu (B s)) (bohrMu (B (s + 1))) (bohrEps2 η)
        (fun z => by rw [abs_of_nonneg (hf0 z)]; exact hf1 z)
        (bohrMu_nonneg (B (s + 1))) (avgR_bohrMu (hB_ne (s + 1)))
        (fun y hy => hW_reg_mu s y (hsupp_in_W s y hy)) x
    have hl2_diff : l2SqR (fun x => w x - us x) ≤ (bohrEps2 η) ^ 2 := by
      calc
        l2SqR (fun x => w x - us x) ≤ avgR (N := N) (fun _ => (bohrEps2 η) ^ 2) := by
          unfold l2SqR
          refine avgR_mono (fun x => ?_)
          have h1 : |w x - us x| ≤ bohrEps2 η := by rw [abs_sub_comm]; exact hpt x
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          simpa [sq_abs] using h2
        _ = (bohrEps2 η) ^ 2 := avgR_const _
    have hl2_close : l2SqR us - l2SqR w ≤ 2 * bohrEps2 η := by
      have hsub_eq : l2SqR us - l2SqR w = avgR (fun x => (us x - w x) * (us x + w x)) := by
        unfold l2SqR
        rw [← avgR_sub]
        congr 1; funext x; ring
      rw [hsub_eq]
      calc
        avgR (fun x => (us x - w x) * (us x + w x))
            ≤ avgR (N := N) (fun _ => 2 * bohrEps2 η) := by
              refine avgR_mono (fun x => ?_)
              have hus0 : 0 ≤ us x := convR_nonneg hf0 (bohrMu_nonneg _) x
              have hus1 : us x ≤ 1 := convR_le_one hf1 (bohrMu_nonneg _) (avgR_bohrMu (hB_ne s)) x
              have hw0 : 0 ≤ w x := convR_nonneg (fun z => convR_nonneg hf0 (bohrMu_nonneg _) z)
                (bohrMu_nonneg _) x
              have hw1 : w x ≤ 1 := convR_le_one
                (fun z => convR_le_one hf1 (bohrMu_nonneg _) (avgR_bohrMu (hB_ne (s + 1))) z)
                (bohrMu_nonneg _) (avgR_bohrMu (hB_ne s)) x
              have hle := (abs_le.mp (hpt x)).2
              have hε2_pos := bohrEps2_pos hη0
              nlinarith
        _ = 2 * bohrEps2 η := avgR_const _
    have hposdef := l2_sub_conv_posdef_le us1 (hB_ne s) (hB_sym s)
    have htri : l2SqR (fun x => us1 x - us x) ≤
        2 * l2SqR (fun x => us1 x - w x) + 2 * l2SqR (fun x => w x - us x) := by
      unfold l2SqR
      rw [← avgR_const_mul, ← avgR_const_mul, ← avgR_add]
      refine avgR_mono (fun x => ?_)
      nlinarith [sq_nonneg ((us1 x - w x) - (w x - us x))]
    have hε2_sq : (bohrEps2 η) ^ 2 ≤ bohrEps2 η := by
      nlinarith [bohrEps2_pos hη0, bohrEps2_le_one hη1]
    linarith
  have hexists_s : ∃ s < bohrSmax η,
      l2SqR (fun x => u (s + 1) x - u s x) + l2SqR (fun x => v (s + 1) x - v s x) ≤
        (bohrEpsReg η) ^ 2 := by
    by_contra hall
    push Not at hall
    set S := bohrSmax η
    have hsum_gt : (S : ℝ) * (bohrEpsReg η) ^ 2 <
        ∑ s ∈ Finset.range S,
          (l2SqR (fun x => u (s + 1) x - u s x) + l2SqR (fun x => v (s + 1) x - v s x)) := by
      have hne : (Finset.range S).Nonempty := ⟨0, Finset.mem_range.mpr (bohrSmax_pos hη0)⟩
      calc
        (S : ℝ) * (bohrEpsReg η) ^ 2 = ∑ _s ∈ Finset.range S, (bohrEpsReg η) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ < ∑ s ∈ Finset.range S,
            (l2SqR (fun x => u (s + 1) x - u s x) + l2SqR (fun x => v (s + 1) x - v s x)) :=
          Finset.sum_lt_sum_of_nonempty hne (fun s hs => hall s (Finset.mem_range.mp hs))
    let E : ℕ → ℝ := fun s => l2SqR (u s) + l2SqR (v s)
    have hsum_le :
        ∑ s ∈ Finset.range S,
          (l2SqR (fun x => u (s + 1) x - u s x) + l2SqR (fun x => v (s + 1) x - v s x)) ≤
        2 * (E S - E 0) + 12 * (S : ℝ) * bohrEps2 η := by
      calc
        ∑ s ∈ Finset.range S,
            (l2SqR (fun x => u (s + 1) x - u s x) + l2SqR (fun x => v (s + 1) x - v s x))
            ≤ ∑ s ∈ Finset.range S, (2 * (E (s + 1) - E s) + 12 * bohrEps2 η) := by
              refine Finset.sum_le_sum (fun s _ => ?_)
              have hA := hstep_energy fA hfA0 hfA1 s
              have hB := hstep_energy fB hfB0 hfB1 s
              dsimp only [E, u, v]
              linarith
        _ = 2 * (∑ s ∈ Finset.range S, (E (s + 1) - E s)) +
            ∑ _s ∈ Finset.range S, (12 * bohrEps2 η) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * (E S - E 0) + 12 * (S : ℝ) * bohrEps2 η := by
              rw [Finset.sum_range_sub E S, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
    have hE0_nn : 0 ≤ E 0 := by
      dsimp only [E, l2SqR]
      exact add_nonneg (avgR_nonneg (fun _ => sq_nonneg _)) (avgR_nonneg (fun _ => sq_nonneg _))
    have hES_le2 : E S ≤ 2 := by
      have huS : l2SqR (u S) ≤ 1 := by
        calc
          l2SqR (u S) ≤ avgR (N := N) (fun _ => (1 : ℝ)) := by
            unfold l2SqR
            refine avgR_mono (fun x => ?_)
            have h0 : 0 ≤ u S x := convR_nonneg hfA0 (bohrMu_nonneg _) x
            have h1 : u S x ≤ 1 := convR_le_one hfA1 (bohrMu_nonneg _) (avgR_bohrMu (hB_ne S)) x
            nlinarith
          _ = 1 := avgR_const 1
      have hvS : l2SqR (v S) ≤ 1 := by
        calc
          l2SqR (v S) ≤ avgR (N := N) (fun _ => (1 : ℝ)) := by
            unfold l2SqR
            refine avgR_mono (fun x => ?_)
            have h0 : 0 ≤ v S x := convR_nonneg hfB0 (bohrMu_nonneg _) x
            have h1 : v S x ≤ 1 := convR_le_one hfB1 (bohrMu_nonneg _) (avgR_bohrMu (hB_ne S)) x
            nlinarith
          _ = 1 := avgR_const 1
      dsimp only [E]; linarith
    have hS_ge : 8 ≤ (S : ℝ) * (bohrEpsReg η) ^ 2 := by
      have hceil : 8 / (bohrEpsReg η) ^ 2 ≤ (S : ℝ) := Nat.le_ceil _
      exact (div_le_iff₀ (sq_pos_of_pos (bohrEpsReg_pos hη0))).mp hceil
    have h12 : 12 * (S : ℝ) * bohrEps2 η ≤ (S : ℝ) * (bohrEpsReg η) ^ 2 / 2 := by
      have h1 := bohrEps2_le_epsReg_sq η
      have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      nlinarith
    linarith
  obtain ⟨s, hs_lt, hs_energy⟩ := hexists_s
  have hu_nn : 0 ≤ l2SqR (fun x => u (s + 1) x - u s x) := avgR_nonneg (fun _ => sq_nonneg _)
  have hv_nn : 0 ≤ l2SqR (fun x => v (s + 1) x - v s x) := avgR_nonneg (fun _ => sq_nonneg _)
  have hW_vol : bohrC η s ≤ ((W' s).card : ℝ) / (N : ℝ) := by
    rcases bohrParam_props hη0 hη1 s with ⟨hKs, hρs0, hρshi⟩
    have hκ0 : 0 < bohrKappaStep η s := bohrRegKappa_pos hKs (bohrEps2_pos hη0)
    have hκ8 : bohrKappaStep η s ≤ 1 / 8 := bohrRegKappa_le_eighth hKs (bohrEps2_pos hη0)
    have hrad_pos : 0 < bohrKappaStep η s * bohrRho η s := mul_pos hκ0 hρs0
    have hrad_le1 : bohrKappaStep η s * bohrRho η s ≤ 1 := by nlinarith
    have hvol := bohr_set_volume_lb (st s).Λ hrad_pos hrad_le1
    have hbase_le1 : bohrKappaStep η s * bohrRho η s / 2 ≤ 1 := by linarith
    have hpow : (bohrKappaStep η s * bohrRho η s / 2) ^ bohrK η s ≤
        (bohrKappaStep η s * bohrRho η s / 2) ^ (st s).Λ.card :=
      pow_le_pow_of_le_one (by positivity) hbase_le1 (st s).hK_le
    exact le_trans hpow hvol
  have hsupp_prefix : ∀ w : ZMod N, bohrMu (B s) w ≠ 0 →
      w ∈ bohrSet ({(1 : ZMod N)} : Finset (ZMod N)) (η / 8) := by
    intro w hw
    obtain ⟨z, hz1, hz2⟩ := bohrMu_support_sub hw
    have hsum := add_mem_bohrSet hz1 hz2
    rw [add_sub_cancel] at hsum
    have hrad : (st s).ρ' + (st s).ρ' ≤ η / 8 := by
      have hhi := (st s).hρ'_hi
      have hρhi := (bohrParam_props hη0 hη1 s).2.2
      linarith
    have h1 := bohrSet_mono_radius (st s).Λ hrad hsum
    have hsub1 : ({(1 : ZMod N)} : Finset (ZMod N)) ⊆ (st s).Λ := by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact (st s).h1_mem
    exact bohrSet_anti_freq hsub1 (η / 8) h1
  have hl2_conv : l2SqR (fun x => convR fA fB x - convR (u (s + 1)) (v (s + 1)) x) ≤
      (bohrDelta' η * bohrThetaStep η s) ^ 2 := by
    rw [← l2Sq_ofReal, ← plancherel]
    have hterm : ∀ ξ : ZMod N,
        ‖fhat (fun x => ((convR fA fB x - convR (u (s + 1)) (v (s + 1)) x : ℝ) : ℂ)) ξ‖ ^ 2 ≤
          (bohrDelta' η * bohrThetaStep η s / 4) ^ 2 * ‖fhat (fun x => (fA x : ℂ)) ξ‖ ^ 2 := by
      intro ξ
      obtain ⟨t, ht0, ht1, ht_eq⟩ := fhat_bohrMu_real_unit (hB_ne (s + 1)) (hB_sym (s + 1)) ξ
      have hfhat_eq :
          fhat (fun x => ((convR fA fB x - convR (u (s + 1)) (v (s + 1)) x : ℝ) : ℂ)) ξ =
          fhat (fun x => (fA x : ℂ)) ξ * fhat (fun x => (fB x : ℂ)) ξ * (((1 - t ^ 2 : ℝ) : ℂ)) := by
        have hfun : (fun x => ((convR fA fB x - convR (u (s + 1)) (v (s + 1)) x : ℝ) : ℂ)) =
            (fun x => conv (fun y => (fA y : ℂ)) (fun y => (fB y : ℂ)) x -
              conv (conv (fun y => (fA y : ℂ)) (fun y => (bohrMu (B (s + 1)) y : ℂ)))
                   (conv (fun y => (fB y : ℂ)) (fun y => (bohrMu (B (s + 1)) y : ℂ))) x) := by
          funext x
          have hu1 : (fun y => (u (s + 1) y : ℂ)) =
              conv (fun y => (fA y : ℂ)) (fun y => (bohrMu (B (s + 1)) y : ℂ)) := by
            funext y; exact (conv_ofReal _ _ y).symm
          have hv1 : (fun y => (v (s + 1) y : ℂ)) =
              conv (fun y => (fB y : ℂ)) (fun y => (bohrMu (B (s + 1)) y : ℂ)) := by
            funext y; exact (conv_ofReal _ _ y).symm
          rw [← hu1, ← hv1, conv_ofReal, conv_ofReal]
          push_cast; rfl
        rw [hfun, fhat_sub, fhat_conv, fhat_conv, fhat_conv, fhat_conv, ht_eq]
        push_cast; ring
      rw [hfhat_eq, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith : 0 ≤ 1 - t ^ 2)]
      have hprod_le : ‖fhat (fun x => (fB x : ℂ)) ξ‖ * (1 - t ^ 2) ≤
          bohrDelta' η * bohrThetaStep η s / 4 := by
        by_cases hξ : ξ ∈ (st (s + 1)).Λ
        · have hB_le1 : ‖fhat (fun x => (fB x : ℂ)) ξ‖ ≤ 1 := by
            unfold fhat avg
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            calc
              (N : ℝ)⁻¹ * ‖∑ x : ZMod N, (fB x : ℂ) * star (charG N ξ x)‖
                  ≤ (N : ℝ)⁻¹ * ∑ x : ZMod N, ‖(fB x : ℂ) * star (charG N ξ x)‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
              _ ≤ avgR (N := N) (fun _ => (1 : ℝ)) := by
                    unfold avgR
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (by positivity)
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfB0 x),
                      norm_star, charG_norm, mul_one]
                    exact hfB1 x
              _ = 1 := avgR_const 1
          have h1t : 1 - t ≤ 4 * Real.pi * (st (s + 1)).ρ' := by
            have hnm := norm_fhat_bohrMu_sub_one_le (hρ'_pos (s + 1)).le hξ
            rw [ht_eq] at hnm
            have hcast : (1 : ℂ) - (t : ℂ) = (((1 - t : ℝ) : ℂ)) := by push_cast; ring
            rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t)] at hnm
            exact hnm
          have hρ_bd : (st (s + 1)).ρ' ≤ bohrDelta' η * bohrThetaStep η s / (32 * Real.pi) :=
            le_trans (st (s + 1)).hρ'_hi (bohrRho_succ_le_pi_bound η s)
          have hpi_pos : 0 < Real.pi := Real.pi_pos
          have h1t_bd : 1 - t ≤ bohrDelta' η * bohrThetaStep η s / 8 := by
            have h1 : 4 * Real.pi * (st (s + 1)).ρ' ≤
                4 * Real.pi * (bohrDelta' η * bohrThetaStep η s / (32 * Real.pi)) :=
              mul_le_mul_of_nonneg_left hρ_bd (by positivity)
            have h2 : 4 * Real.pi * (bohrDelta' η * bohrThetaStep η s / (32 * Real.pi)) =
                bohrDelta' η * bohrThetaStep η s / 8 := by
              field_simp [hpi_pos.ne']
              ring
            linarith
          have h1t2 : 1 - t ^ 2 ≤ bohrDelta' η * bohrThetaStep η s / 4 := by nlinarith
          nlinarith [norm_nonneg (fhat (fun x => (fB x : ℂ)) ξ)]
        · have hBlt : ‖fhat (fun x => (fB x : ℂ)) ξ‖ < bohrEtaNext η s := by
            by_contra hge
            push Not at hge
            exact hξ (buildBohrStage_specB_sub hη0 hη1 fA fB hfA0 hfA1 hfB0 hfB1 s ξ hge)
          have h1t2 : 1 - t ^ 2 ≤ 1 := by nlinarith
          unfold bohrEtaNext at hBlt
          nlinarith [norm_nonneg (fhat (fun x => (fB x : ℂ)) ξ)]
      have hsq : (‖fhat (fun x => (fB x : ℂ)) ξ‖ * (1 - t ^ 2)) ^ 2 ≤
          (bohrDelta' η * bohrThetaStep η s / 4) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (by nlinarith)) hprod_le 2
      have heq : (‖fhat (fun x => (fA x : ℂ)) ξ‖ * ‖fhat (fun x => (fB x : ℂ)) ξ‖ * (1 - t ^ 2)) ^ 2 =
          (‖fhat (fun x => (fB x : ℂ)) ξ‖ * (1 - t ^ 2)) ^ 2 * ‖fhat (fun x => (fA x : ℂ)) ξ‖ ^ 2 := by
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc
      ∑ ξ : ZMod N, ‖fhat (fun x => ((convR fA fB x - convR (u (s + 1)) (v (s + 1)) x : ℝ) : ℂ)) ξ‖ ^ 2
          ≤ ∑ ξ : ZMod N, (bohrDelta' η * bohrThetaStep η s / 4) ^ 2 * ‖fhat (fun x => (fA x : ℂ)) ξ‖ ^ 2 :=
            Finset.sum_le_sum (fun ξ _ => hterm ξ)
      _ = (bohrDelta' η * bohrThetaStep η s / 4) ^ 2 * ∑ ξ : ZMod N, ‖fhat (fun x => (fA x : ℂ)) ξ‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ = (bohrDelta' η * bohrThetaStep η s / 4) ^ 2 * l2SqR fA := by
            rw [plancherel, l2Sq_ofReal]
      _ ≤ (bohrDelta' η * bohrThetaStep η s / 4) ^ 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            calc
              l2SqR fA ≤ avgR (N := N) (fun _ => (1 : ℝ)) := by
                unfold l2SqR
                refine avgR_mono (fun x => by nlinarith [hfA0 x, hfA1 x])
              _ = 1 := avgR_const 1
      _ ≤ (bohrDelta' η * bohrThetaStep η s) ^ 2 := by
            nlinarith [sq_nonneg (bohrDelta' η * bohrThetaStep η s)]
  refine ⟨s, B s, W' s, B (s + 1), hs_lt, hB_ne s, hW_ne s, hB_ne (s + 1),
    fun _ hy => neg_mem_bohrSet hy, hW_vol, hW_reg_mu s, hsupp_prefix,
    by linarith, by linarith, hl2_conv⟩

/-!
# Part 3d: Prefix-Preserving Two-Scale Bohr-Set Regularity Reduction (Link 4a)

Converts noisy prefix lower bounds on `S_D, S_V ⊆ [0, m)` into regular subsets
`A_tilde, B_tilde ⊆ [0, m)` whose sumset on `[0, m)` is controlled by the
`θ * m`-popular sumset `popularSumset S_D S_V θ m`, with `θ = bohrTheta η > 0`
explicit and independent of `m`.
-/

/-- Exact sumset representation count `r_{A + B}(n) = |{(a, b) ∈ A × B : a + b = n}|`. -/
def sumRepNat (A B : Finset ℕ) (n : ℕ) : ℕ :=
  (A.filter (fun a => a ≤ n ∧ n - a ∈ B)).card

/-- The `θ * m`-popular sumset `(A +_θ B) ∩ [0, m)`. -/
noncomputable def popularSumset (A B : Finset ℕ) (θ : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun n => θ * (m : ℝ) ≤ (sumRepNat A B n : ℝ))

/-- Indicator embedding of a subset of `[0, m)` into `ZMod (2 * m)`. -/
noncomputable def indSet (S : Finset ℕ) (m : ℕ) (x : ZMod (2 * m)) : ℝ :=
  if x.val ∈ S then 1 else 0

lemma indSet_nonneg (S : Finset ℕ) (m : ℕ) (x : ZMod (2 * m)) : 0 ≤ indSet S m x := by
  unfold indSet; split_ifs <;> norm_num

lemma indSet_le_one (S : Finset ℕ) (m : ℕ) (x : ZMod (2 * m)) : indSet S m x ≤ 1 := by
  unfold indSet; split_ifs <;> norm_num

private lemma convR_indSet_eq_sumRepNat (m : ℕ) (_hm : 1 ≤ m) [NeZero (2 * m)]
    (S_D S_V : Finset ℕ) (hSD : ∀ a ∈ S_D, a < m) (hSV : ∀ b ∈ S_V, b < m)
    (n : ℕ) (hn : n < m) :
    convR (indSet S_D m) (indSet S_V m) (n : ZMod (2 * m)) =
      (sumRepNat S_D S_V n : ℝ) / (2 * (m : ℝ)) := by
  unfold convR avgR
  have hsum_card :
      ∑ y : ZMod (2 * m), indSet S_D m y * indSet S_V m ((n : ZMod (2 * m)) - y) =
      ((Finset.univ.filter (fun y : ZMod (2 * m) =>
        y.val ∈ S_D ∧ ((n : ZMod (2 * m)) - y).val ∈ S_V)).card : ℝ) := by
    have hpt : ∀ y : ZMod (2 * m),
        indSet S_D m y * indSet S_V m ((n : ZMod (2 * m)) - y) =
        if y.val ∈ S_D ∧ ((n : ZMod (2 * m)) - y).val ∈ S_V then 1 else 0 := by
      intro y
      unfold indSet
      by_cases h1 : y.val ∈ S_D <;> by_cases h2 : ((n : ZMod (2 * m)) - y).val ∈ S_V <;>
        simp [h1, h2]
    simp_rw [hpt, Finset.sum_boole]
  rw [hsum_card]
  have hbij :
      (Finset.univ.filter (fun y : ZMod (2 * m) =>
        y.val ∈ S_D ∧ ((n : ZMod (2 * m)) - y).val ∈ S_V)).card = sumRepNat S_D S_V n := by
    unfold sumRepNat
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hyD, hyV⟩
      set a := y.val
      set b := ((n : ZMod (2 * m)) - y).val
      have ha_lt : a < m := hSD a hyD
      have hb_lt : b < m := hSV b hyV
      have hcast : ((a + b : ℕ) : ZMod (2 * m)) = (n : ZMod (2 * m)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]
      have hval_eq : a + b = n := by
        have h1 := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt (by omega : a + b < 2 * m),
          ZMod.val_natCast_of_lt (by omega : n < 2 * m)] at h1
        exact h1
      exact Finset.mem_filter.mpr ⟨hyD, by omega, by rwa [show n - a = b by omega]⟩
    · intro y1 _ y2 _ h
      exact ZMod.val_injective (2 * m) h
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haD, ha_le, hna_V⟩
      have ha_lt : a < m := hSD a haD
      refine ⟨(a : ZMod (2 * m)), ?_, ZMod.val_natCast_of_lt (by omega : a < 2 * m)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rwa [ZMod.val_natCast_of_lt (by omega : a < 2 * m)]
      · have hsub_cast : (n : ZMod (2 * m)) - (a : ZMod (2 * m)) = ((n - a : ℕ) : ZMod (2 * m)) := by
          rw [Nat.cast_sub ha_le]
        rw [hsub_cast, ZMod.val_natCast_of_lt (by omega : n - a < 2 * m)]
        exact hna_V
  rw [hbij]
  push_cast
  ring

private lemma sq_avgR_le_l2SqR {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    (avgR (fun x => |h x|)) ^ 2 ≤ l2SqR h := by
  set c : ℝ := avgR (fun x => |h x|)
  have hvar : 0 ≤ avgR (fun x => (|h x| - c) ^ 2) := avgR_nonneg (fun _ => sq_nonneg _)
  have hexp : avgR (fun x => (|h x| - c) ^ 2) = l2SqR h - c ^ 2 := by
    have hpt : ∀ x : ZMod N, (|h x| - c) ^ 2 = (h x) ^ 2 - 2 * c * |h x| + c ^ 2 := by
      intro x; rw [sub_sq, sq_abs]; ring
    simp_rw [hpt]
    rw [avgR_add, avgR_sub, avgR_const_mul, avgR_const]
    change l2SqR h - 2 * c * c + c ^ 2 = l2SqR h - c ^ 2
    ring
  linarith

private lemma sum_range_convR_indSet_ge (m : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)]
    {η : ℝ} (_hη0 : 0 < η) (_hη1 : η < 1 / 4)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a < m) (r : ℕ) (_hr_le : r ≤ m)
    (B : Finset (ZMod (2 * m))) (hB : B.Nonempty)
    (hsupp : ∀ w : ZMod (2 * m), bohrMu B w ≠ 0 →
      w ∈ bohrSet ({(1 : ZMod (2 * m))} : Finset (ZMod (2 * m))) (η / 8)) :
    ((S.filter (· < r)).card : ℝ) - (η / 4) * (m : ℝ) ≤
      ∑ x ∈ Finset.range r, convR (indSet S m) (bohrMu B) (x : ZMod (2 * m)) := by
  have h2m_gt1 : 1 < 2 * m := by omega
  have : Fact (1 < 2 * m) := ⟨h2m_gt1⟩
  have hswap :
      ∑ x ∈ Finset.range r, convR (indSet S m) (bohrMu B) (x : ZMod (2 * m)) =
      avgR (fun w => bohrMu B w * ∑ x ∈ Finset.range r, indSet S m ((x : ZMod (2 * m)) - w)) := by
    have hcomm : ∀ x : ℕ, convR (indSet S m) (bohrMu B) (x : ZMod (2 * m)) =
        avgR (fun w => bohrMu B w * indSet S m ((x : ZMod (2 * m)) - w)) := by
      intro x
      rw [convR_comm]; rfl
    simp_rw [hcomm]
    unfold avgR
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun w _ => ?_)
    dsimp only
    rw [Finset.mul_sum]
  rw [hswap]
  have hw_bound : ∀ w : ZMod (2 * m), bohrMu B w ≠ 0 →
      ((S.filter (· < r)).card : ℝ) - (η / 4) * (m : ℝ) ≤
        ∑ x ∈ Finset.range r, indSet S m ((x : ZMod (2 * m)) - w) := by
    intro w hw
    have hw_bohr := hsupp w hw
    have htd : torusDist (phase (2 * m) 1 w) ≤ η / 8 :=
      (Finset.mem_filter.mp hw_bohr).2 1 (Finset.mem_singleton_self 1)
    set t : ℝ := (w.val : ℝ) / (2 * (m : ℝ))
    have hphase_eq : phase (2 * m) 1 w = t := by
      unfold phase
      rw [ZMod.val_one (2 * m), one_mul]
      push_cast; rfl
    rw [hphase_eq] at htd
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      have hlt : w.val < 2 * m := ZMod.val_lt w
      have hpos : (0 : ℝ) < 2 * (m : ℝ) := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        positivity
      rw [div_lt_one hpos]
      exact_mod_cast hlt
    have hdichot : (w.val : ℝ) ≤ (η / 4) * (m : ℝ) ∨
        ((2 * m - w.val : ℕ) : ℝ) ≤ (η / 4) * (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      by_cases hrt : round t ≤ 0
      · left
        have hrtR : (round t : ℝ) ≤ 0 := by exact_mod_cast hrt
        have ht_le : t ≤ η / 8 := by
          have habs := abs_le.mp htd
          linarith
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mp ht_le
        linarith
      · right
        have hrt1 : (1 : ℤ) ≤ round t := by omega
        have hrtR : (1 : ℝ) ≤ (round t : ℝ) := by exact_mod_cast hrt1
        have h1t_le : 1 - t ≤ η / 8 := by
          have habs := abs_le.mp htd
          linarith
        have hlt_le : w.val ≤ 2 * m := (ZMod.val_lt w).le
        have hsubR : ((2 * m - w.val : ℕ) : ℝ) = 2 * (m : ℝ) - (w.val : ℝ) := by
          rw [Nat.cast_sub hlt_le]; push_cast; ring
        rw [hsubR]
        have h1t_eq : 1 - t = (2 * (m : ℝ) - (w.val : ℝ)) / (2 * (m : ℝ)) := by
          dsimp only [t]; field_simp [hm_pos.ne']
        rw [h1t_eq] at h1t_le
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mp h1t_le
        linarith
    rcases hdichot with hd_lo | hd_hi
    · set d : ℕ := w.val
      let S_good := S.filter (fun a => a < r ∧ a + d < r)
      have hcard_sum : (S_good.card : ℝ) ≤
          ∑ x ∈ Finset.range r, indSet S m ((x : ZMod (2 * m)) - w) := by
        have hsub_range : S_good.image (· + d) ⊆ Finset.range r := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.2
        have hcard_img : S_good.card = (S_good.image (· + d)).card :=
          (Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)).symm
        calc
          (S_good.card : ℝ) = ((S_good.image (· + d)).card : ℝ) := by exact_mod_cast hcard_img
          _ = ∑ _x ∈ S_good.image (· + d), (1 : ℝ) := by simp
          _ ≤ ∑ x ∈ S_good.image (· + d), indSet S m ((x : ZMod (2 * m)) - w) := by
                refine Finset.sum_le_sum (fun x hx => ?_)
                rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
                have haS : a ∈ S := (Finset.mem_filter.mp ha).1
                have ha_lt : a < m := hS a haS
                have heq : (((a + d : ℕ) : ZMod (2 * m)) - w) = (a : ZMod (2 * m)) := by
                  rw [Nat.cast_add, show (d : ZMod (2 * m)) = w from ZMod.natCast_zmod_val w,
                    add_sub_cancel_right]
                rw [heq]
                unfold indSet
                rw [ZMod.val_natCast_of_lt (by omega : a < 2 * m)]
                simp [haS]
          _ ≤ ∑ x ∈ Finset.range r, indSet S m ((x : ZMod (2 * m)) - w) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun x _ _ => indSet_nonneg S m _)
      have hsdiff_le : ((S.filter (· < r)) \ S_good).card ≤ d := by
        have hsub_ico : (S.filter (· < r)) \ S_good ⊆ Finset.Ico (r - d) r := by
          intro a ha
          simp only [S_good, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico] at ha ⊢
          rcases ha with ⟨⟨haS, har⟩, hnot⟩
          have hge : ¬(a + d < r) := fun h => hnot ⟨haS, har, h⟩
          omega
        have hico_card : (Finset.Ico (r - d) r).card ≤ d := by
          rw [Nat.card_Ico]; omega
        exact le_trans (Finset.card_le_card hsub_ico) hico_card
      have hSgood_sub : S_good ⊆ S.filter (· < r) := by
        intro a ha
        simp only [S_good, Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.1⟩
      have hcard_nat : (S.filter (· < r)).card ≤ S_good.card + d := by
        have hsd : ((S.filter (· < r)) \ S_good).card = (S.filter (· < r)).card - S_good.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSgood_sub]
        have hle := Finset.card_le_card hSgood_sub
        omega
      have hcard_R : ((S.filter (· < r)).card : ℝ) ≤ (S_good.card : ℝ) + (d : ℝ) := by
        exact_mod_cast hcard_nat
      linarith
    · set d : ℕ := 2 * m - w.val
      let S_good := S.filter (fun a => d ≤ a ∧ a < r)
      have hwd : (d : ZMod (2 * m)) + w = 0 := by
        have hlt : w.val ≤ 2 * m := (ZMod.val_lt w).le
        have h1 : (d : ZMod (2 * m)) + (w.val : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hlt]
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self] at h1
        exact h1
      have hcard_sum : (S_good.card : ℝ) ≤
          ∑ x ∈ Finset.range r, indSet S m ((x : ZMod (2 * m)) - w) := by
        have hsub_range : S_good.image (· - d) ⊆ Finset.range r := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          have ha' := (Finset.mem_filter.mp ha).2
          exact Finset.mem_range.mpr (by omega)
        have hcard_img : S_good.card = (S_good.image (· - d)).card := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro a1 ha1 a2 ha2 h
          simp only [Finset.mem_coe, S_good, Finset.mem_filter] at ha1 ha2
          dsimp only at h
          omega
        calc
          (S_good.card : ℝ) = ((S_good.image (· - d)).card : ℝ) := by exact_mod_cast hcard_img
          _ = ∑ _x ∈ S_good.image (· - d), (1 : ℝ) := by simp
          _ ≤ ∑ x ∈ S_good.image (· - d), indSet S m ((x : ZMod (2 * m)) - w) := by
                refine Finset.sum_le_sum (fun x hx => ?_)
                rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
                have haS : a ∈ S := (Finset.mem_filter.mp ha).1
                have ha_ge : d ≤ a := (Finset.mem_filter.mp ha).2.1
                have ha_lt : a < m := hS a haS
                have heq : (((a - d : ℕ) : ZMod (2 * m)) - w) = (a : ZMod (2 * m)) := by
                  have hneg : -w = (d : ZMod (2 * m)) := by
                    calc
                      -w = (d : ZMod (2 * m)) + w - w := by rw [hwd, zero_sub]
                      _ = (d : ZMod (2 * m)) := add_sub_cancel_right _ _
                  rw [sub_eq_add_neg, hneg, ← Nat.cast_add, Nat.sub_add_cancel ha_ge]
                rw [heq]
                unfold indSet
                rw [ZMod.val_natCast_of_lt (by omega : a < 2 * m)]
                simp [haS]
          _ ≤ ∑ x ∈ Finset.range r, indSet S m ((x : ZMod (2 * m)) - w) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun x _ _ => indSet_nonneg S m _)
      have hsdiff_le : ((S.filter (· < r)) \ S_good).card ≤ d := by
        have hsub_rng : (S.filter (· < r)) \ S_good ⊆ Finset.range d := by
          intro a ha
          simp only [S_good, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at ha ⊢
          rcases ha with ⟨⟨haS, har⟩, hnot⟩
          have hlt : ¬(d ≤ a) := fun h => hnot ⟨haS, h, har⟩
          omega
        exact le_trans (Finset.card_le_card hsub_rng) (by simp)
      have hSgood_sub : S_good ⊆ S.filter (· < r) := by
        intro a ha
        simp only [S_good, Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.2⟩
      have hcard_nat : (S.filter (· < r)).card ≤ S_good.card + d := by
        have hsd : ((S.filter (· < r)) \ S_good).card = (S.filter (· < r)).card - S_good.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSgood_sub]
        have hle := Finset.card_le_card hSgood_sub
        omega
      have hcard_R : ((S.filter (· < r)).card : ℝ) ≤ (S_good.card : ℝ) + (d : ℝ) := by
        exact_mod_cast hcard_nat
      linarith
  calc
    ((S.filter (· < r)).card : ℝ) - (η / 4) * (m : ℝ)
        = avgR (fun w : ZMod (2 * m) => bohrMu B w * (((S.filter (· < r)).card : ℝ) - (η / 4) * (m : ℝ))) := by
          have := avgR_const_mul (((S.filter (· < r)).card : ℝ) - (η / 4) * (m : ℝ)) (bohrMu B)
          rw [avgR_bohrMu hB, mul_one] at this
          simpa [mul_comm] using this.symm
    _ ≤ avgR (fun w => bohrMu B w * ∑ x ∈ Finset.range r, indSet S m ((x : ZMod (2 * m)) - w)) := by
          refine avgR_mono (fun w => ?_)
          by_cases hw : bohrMu B w = 0
          · simp [hw]
          · exact mul_le_mul_of_nonneg_left (hw_bound w hw) (bohrMu_nonneg B w)

private lemma badSet_card_le (m : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)] {η : ℝ} (hη0 : 0 < η)
    (W' : Finset (ZMod (2 * m))) (hW' : W'.Nonempty)
    (u u' : ZMod (2 * m) → ℝ)
    (hl2 : l2SqR (fun x => u' x - u x) ≤ (bohrEpsReg η) ^ 2) :
    ((Finset.univ.filter (fun a : ZMod (2 * m) =>
        bohrTau η / 16 < (W'.card : ℝ)⁻¹ * ∑ y ∈ W', |u' (a + y) - u (a + y)|)).card : ℝ) ≤
      (η / 4) * (m : ℝ) := by
  set Bad := Finset.univ.filter (fun a : ZMod (2 * m) =>
    bohrTau η / 16 < (W'.card : ℝ)⁻¹ * ∑ y ∈ W', |u' (a + y) - u (a + y)|)
  have hWpos : (0 : ℝ) < (W'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW')
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  have havg_eq :
      avgR (fun a : ZMod (2 * m) => (W'.card : ℝ)⁻¹ * ∑ y ∈ W', |u' (a + y) - u (a + y)|) =
      avgR (fun a : ZMod (2 * m) => |u' a - u a|) := by
    rw [avgR_const_mul]
    unfold avgR
    rw [Finset.sum_comm]
    have hinner : ∀ y ∈ W',
        ∑ a : ZMod (2 * m), |u' (a + y) - u (a + y)| = ∑ a : ZMod (2 * m), |u' a - u a| := by
      intro y _
      exact Equiv.sum_comp (Equiv.addRight y) (fun a => |u' a - u a|)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    field_simp [hWpos.ne']
  have hl1_le : avgR (fun a : ZMod (2 * m) => |u' a - u a|) ≤ bohrEpsReg η := by
    have hsq := le_trans (sq_avgR_le_l2SqR (fun a => u' a - u a)) hl2
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (avgR_nonneg (fun _ => abs_nonneg _)),
      Real.sqrt_sq (bohrEpsReg_pos hη0).le] at h1
  have hmarkov : ((Bad.card : ℝ) / (2 * (m : ℝ))) * (bohrTau η / 16) ≤
      avgR (fun a : ZMod (2 * m) => (W'.card : ℝ)⁻¹ * ∑ y ∈ W', |u' (a + y) - u (a + y)|) := by
    unfold avgR
    have hsum_le :
        (Bad.card : ℝ) * (bohrTau η / 16) ≤
        ∑ a : ZMod (2 * m), (W'.card : ℝ)⁻¹ * ∑ y ∈ W', |u' (a + y) - u (a + y)| := by
      calc
        (Bad.card : ℝ) * (bohrTau η / 16) = ∑ _a ∈ Bad, (bohrTau η / 16) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Bad, (W'.card : ℝ)⁻¹ * ∑ y ∈ W', |u' (a + y) - u (a + y)| :=
          Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2.le)
        _ ≤ ∑ a : ZMod (2 * m), (W'.card : ℝ)⁻¹ * ∑ y ∈ W', |u' (a + y) - u (a + y)| :=
          Finset.sum_le_univ_sum_of_nonneg (fun a => mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h2m_pos.le)
    linarith [show (Bad.card : ℝ) / (2 * (m : ℝ)) * (bohrTau η / 16) =
      (2 * (m : ℝ))⁻¹ * ((Bad.card : ℝ) * (bohrTau η / 16)) by ring]
  have hcomb : ((Bad.card : ℝ) / (2 * (m : ℝ))) * (bohrTau η / 16) ≤ bohrEpsReg η := by
    linarith
  have htau_pos : 0 < bohrTau η := hη0
  have hprod : (Bad.card : ℝ) * (η / 16) ≤ (2 * (m : ℝ)) * (η ^ 2 / 128) := by
    unfold bohrTau bohrEpsReg at hcomb
    have h1 := mul_le_mul_of_nonneg_left hcomb h2m_pos.le
    have hsimp : 2 * (m : ℝ) * ((Bad.card : ℝ) / (2 * (m : ℝ)) * (η / 16)) =
        (Bad.card : ℝ) * (η / 16) := by field_simp [h2m_pos.ne']
    linarith
  change (Bad.card : ℝ) ≤ (η / 4) * (m : ℝ)
  nlinarith

private lemma tilde_prefix_lb (m : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)]
    {η β ε : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a < m)
    (hS_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m → β * (r : ℝ) - ε * (m : ℝ) ≤ ((S.filter (· < r)).card : ℝ))
    (B : Finset (ZMod (2 * m))) (hB : B.Nonempty)
    (hsupp : ∀ w : ZMod (2 * m), bohrMu B w ≠ 0 →
      w ∈ bohrSet ({(1 : ZMod (2 * m))} : Finset (ZMod (2 * m))) (η / 8))
    (Bad : Finset (ZMod (2 * m))) (hBad : (Bad.card : ℝ) ≤ (η / 4) * (m : ℝ))
    (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    let u := convR (indSet S m) (bohrMu B)
    let T : Finset ℕ := (Finset.range m).filter (fun a : ℕ => bohrTau η ≤ u (a : ZMod (2 * m)) ∧ (a : ZMod (2 * m)) ∉ Bad)
    (β - η) * (r : ℝ) - (ε + η) * (m : ℝ) ≤ ((T.filter (· < r)).card : ℝ) := by
  intro u T
  have hlow := sum_range_convR_indSet_ge m hm hη0 hη1 S hS r hrm B hB hsupp
  have hS_bd := hS_pref r hr1 hrm
  let BadNat : Finset ℕ := (Finset.range r).filter (fun a => (a : ZMod (2 * m)) ∈ Bad)
  have hBadNat_card : BadNat.card ≤ Bad.card := by
    refine Finset.card_le_card_of_injOn (fun a => (a : ZMod (2 * m))) ?_ ?_
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
    · intro a1 ha1 a2 ha2 h
      have h1 : a1 < 2 * m := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha1).1; omega
      have h2 : a2 < 2 * m := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha2).1; omega
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hu_le1 : ∀ a : ℕ, u (a : ZMod (2 * m)) ≤ 1 := fun a =>
    convR_le_one (indSet_le_one S m) (bohrMu_nonneg B) (avgR_bohrMu hB) _
  have hsum_upper :
      ∑ x ∈ Finset.range r, u (x : ZMod (2 * m)) ≤
        ((T.filter (· < r)).card : ℝ) + (BadNat.card : ℝ) + bohrTau η * (r : ℝ) := by
    have hpt : ∀ x ∈ Finset.range r,
        u (x : ZMod (2 * m)) ≤
          (if x ∈ T.filter (· < r) then (1 : ℝ) else 0) +
          (if x ∈ BadNat then (1 : ℝ) else 0) + bohrTau η := by
      intro x hx
      have hxr : x < r := Finset.mem_range.mp hx
      by_cases hxB : (x : ZMod (2 * m)) ∈ Bad
      · have hxBN : x ∈ BadNat := Finset.mem_filter.mpr ⟨hx, hxB⟩
        have h1 := hu_le1 x
        have hnn : (0 : ℝ) ≤ if x ∈ T.filter (· < r) then 1 else 0 := by split_ifs <;> norm_num
        rw [ite_eq_left_iff.mpr (fun h => absurd hxBN h)]
        unfold bohrTau; linarith
      · by_cases hxu : bohrTau η ≤ u (x : ZMod (2 * m))
        · have hxT : x ∈ T.filter (· < r) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hxu, hxB⟩, hxr⟩
          have h1 := hu_le1 x
          have hnn : (0 : ℝ) ≤ if x ∈ BadNat then 1 else 0 := by split_ifs <;> norm_num
          rw [ite_eq_left_iff.mpr (fun h => absurd hxT h)]
          unfold bohrTau; linarith
        · push Not at hxu
          have hnn1 : (0 : ℝ) ≤ if x ∈ T.filter (· < r) then 1 else 0 := by split_ifs <;> norm_num
          have hnn2 : (0 : ℝ) ≤ if x ∈ BadNat then 1 else 0 := by split_ifs <;> norm_num
          linarith
    calc
      ∑ x ∈ Finset.range r, u (x : ZMod (2 * m))
          ≤ ∑ x ∈ Finset.range r,
              ((if x ∈ T.filter (· < r) then (1 : ℝ) else 0) +
               (if x ∈ BadNat then (1 : ℝ) else 0) + bohrTau η) :=
            Finset.sum_le_sum hpt
      _ = (∑ x ∈ Finset.range r, if x ∈ T.filter (· < r) then (1 : ℝ) else 0) +
          (∑ x ∈ Finset.range r, if x ∈ BadNat then (1 : ℝ) else 0) +
          (∑ _x ∈ Finset.range r, bohrTau η) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = ((T.filter (· < r)).card : ℝ) + (BadNat.card : ℝ) + bohrTau η * (r : ℝ) := by
            have hTsub : T.filter (· < r) ⊆ Finset.range r := fun x hx =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
            have hBNsub : BadNat ⊆ Finset.range r := Finset.filter_subset _ _
            rw [Finset.sum_boole, Finset.sum_boole, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have h1 : (Finset.range r).filter (· ∈ T.filter (· < r)) = T.filter (· < r) := by
              ext x; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hTsub (Finset.mem_filter.mpr h), h⟩⟩
            have h2 : (Finset.range r).filter (· ∈ BadNat) = BadNat := by
              ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hBNsub h, h⟩⟩
            rw [h1, h2]; ring
  have hBadNat_R : (BadNat.card : ℝ) ≤ (Bad.card : ℝ) := by exact_mod_cast hBadNat_card
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  unfold bohrTau at hsum_upper
  linarith

/-- **Link 4a (Prefix-Preserving Two-Scale Bohr-Set Regularity on `ZMod (2 * m)`)**:
For any `η ∈ (0, 1/4)`, with the explicit `m`-independent popularity threshold `θ = bohrTheta η > 0`,
noisy prefix bounds on `S_D, S_V ⊆ [0, m)` produce subsets `A_tilde, B_tilde ⊆ [0, m)` preserving
prefix densities `(β - η, γ - η)` with slack `ε + η` such that
`|(S_D +_θ S_V) ∩ [0, m)| ≥ |(A_tilde + B_tilde) ∩ [0, m)| - η * m`. -/
theorem bohr_popular_sumset_reduction {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (m : ℕ) (hm : 1 ≤ m) (β γ ε : ℝ)
    (S_D S_V : Finset ℕ) (hSD : ∀ a ∈ S_D, a < m) (hSV : ∀ b ∈ S_V, b < m)
    (hSD_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m → β * (r : ℝ) - ε * (m : ℝ) ≤ ((S_D.filter (· < r)).card : ℝ))
    (hSV_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m → γ * (r : ℝ) - ε * (m : ℝ) ≤ ((S_V.filter (· < r)).card : ℝ)) :
    ∃ A_tilde B_tilde : Finset ℕ,
      (∀ a ∈ A_tilde, a < m) ∧
      (∀ b ∈ B_tilde, b < m) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ m →
        (β - η) * (r : ℝ) - (ε + η) * (m : ℝ) ≤ ((A_tilde.filter (· < r)).card : ℝ)) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ m →
        (γ - η) * (r : ℝ) - (ε + η) * (m : ℝ) ≤ ((B_tilde.filter (· < r)).card : ℝ)) ∧
      ((((A_tilde + B_tilde).filter (· < m)).card : ℝ) - η * (m : ℝ)) ≤
        ((popularSumset S_D S_V (bohrTheta η) m).card : ℝ) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  set fA := indSet S_D m
  set fB := indSet S_V m
  obtain ⟨s, B_s, W'_s, B_s1, hs_lt, hBs_ne, hW'_ne, hBs1_ne, hW'_sym, hW'_vol, hW'_reg,
    hBs_supp, hu_l2, hv_l2, hconv_l2⟩ :=
    bohr_energy_increment_stop hη0 hη1 fA fB
      (indSet_nonneg S_D m) (indSet_le_one S_D m)
      (indSet_nonneg S_V m) (indSet_le_one S_V m)
  set u_s := convR fA (bohrMu B_s)
  set u_s1 := convR fA (bohrMu B_s1)
  set v_s := convR fB (bohrMu B_s)
  set v_s1 := convR fB (bohrMu B_s1)
  let BadA : Finset (ZMod (2 * m)) := Finset.univ.filter (fun a =>
    bohrTau η / 16 < (W'_s.card : ℝ)⁻¹ * ∑ y ∈ W'_s, |u_s1 (a + y) - u_s (a + y)|)
  let BadB : Finset (ZMod (2 * m)) := Finset.univ.filter (fun b =>
    bohrTau η / 16 < (W'_s.card : ℝ)⁻¹ * ∑ y ∈ W'_s, |v_s1 (b + y) - v_s (b + y)|)
  have hBadA_le : (BadA.card : ℝ) ≤ (η / 4) * (m : ℝ) :=
    badSet_card_le m hm hη0 W'_s hW'_ne u_s u_s1 hu_l2
  have hBadB_le : (BadB.card : ℝ) ≤ (η / 4) * (m : ℝ) :=
    badSet_card_le m hm hη0 W'_s hW'_ne v_s v_s1 hv_l2
  let A_tilde : Finset ℕ := (Finset.range m).filter (fun a =>
    bohrTau η ≤ u_s (a : ZMod (2 * m)) ∧ (a : ZMod (2 * m)) ∉ BadA)
  let B_tilde : Finset ℕ := (Finset.range m).filter (fun b =>
    bohrTau η ≤ v_s (b : ZMod (2 * m)) ∧ (b : ZMod (2 * m)) ∉ BadB)
  have hA_sub : ∀ a ∈ A_tilde, a < m := fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hB_sub : ∀ b ∈ B_tilde, b < m := fun b hb => Finset.mem_range.mp (Finset.mem_filter.mp hb).1
  have hA_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      (β - η) * (r : ℝ) - (ε + η) * (m : ℝ) ≤ ((A_tilde.filter (· < r)).card : ℝ) :=
    fun r hr1 hrm => tilde_prefix_lb m hm hη0 hη1 S_D hSD hSD_pref B_s hBs_ne hBs_supp BadA hBadA_le r hr1 hrm
  have hB_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      (γ - η) * (r : ℝ) - (ε + η) * (m : ℝ) ≤ ((B_tilde.filter (· < r)).card : ℝ) :=
    fun r hr1 hrm => tilde_prefix_lb m hm hη0 hη1 S_V hSV hSV_pref B_s hBs_ne hBs_supp BadB hBadB_le r hr1 hrm
  have hshift_smooth : ∀ (f : ZMod (2 * m) → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      ∀ (a y : ZMod (2 * m)), y ∈ W'_s →
        |convR f (bohrMu B_s) (a + y) - convR f (bohrMu B_s) a| ≤ bohrTau η / 4 := by
    intro f hf0 hf1 a y hy
    have hdiff : convR f (bohrMu B_s) (a + y) - convR f (bohrMu B_s) a =
        avgR (fun z => f z * (bohrMu B_s (a + y - z) - bohrMu B_s (a - z))) := by
      unfold convR; rw [← avgR_sub]; congr 1; funext z; ring
    rw [hdiff]
    have h1 : |avgR (fun z => f z * (bohrMu B_s (a + y - z) - bohrMu B_s (a - z)))| ≤
        avgR (fun z => |bohrMu B_s (a + y - z) - bohrMu B_s (a - z)|) := by
      unfold avgR
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        |∑ z : ZMod (2 * m), f z * (bohrMu B_s (a + y - z) - bohrMu B_s (a - z))|
            ≤ ∑ z : ZMod (2 * m), |f z * (bohrMu B_s (a + y - z) - bohrMu B_s (a - z))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z : ZMod (2 * m), |bohrMu B_s (a + y - z) - bohrMu B_s (a - z)| := by
              refine Finset.sum_le_sum (fun z _ => ?_)
              rw [abs_mul, abs_of_nonneg (hf0 z)]
              nlinarith [hf1 z, abs_nonneg (bohrMu B_s (a + y - z) - bohrMu B_s (a - z))]
    have h2 : avgR (fun z => |bohrMu B_s (a + y - z) - bohrMu B_s (a - z)|) =
        avgR (fun w => |bohrMu B_s w - bohrMu B_s (w - y)|) := by
      unfold avgR; congr 1
      refine Fintype.sum_equiv (Equiv.subLeft (a + y)) _ _ (fun z => ?_)
      simp only [Equiv.subLeft_apply]
      congr 2; congr 1; abel
    rw [h2] at h1
    exact le_trans h1 (le_trans (hW'_reg y hy) (bohrEps2_le_tau_div_four η))
  have hconv_lower : ∀ n ∈ (A_tilde + B_tilde).filter (· < m),
      2 * bohrThetaStep η s ≤ convR u_s1 v_s1 (n : ZMod (2 * m)) := by
    intro n hn
    rcases Finset.mem_add.mp (Finset.mem_filter.mp hn).1 with ⟨a, ha, b, hb, rfl⟩
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    set aG : ZMod (2 * m) := (a : ZMod (2 * m))
    set bG : ZMod (2 * m) := (b : ZMod (2 * m))
    have hWpos : (0 : ℝ) < (W'_s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW'_ne)
    have ha_avg : (W'_s.card : ℝ)⁻¹ * ∑ y ∈ W'_s, |u_s1 (aG + y) - u_s (aG + y)| ≤ bohrTau η / 16 := by
      by_contra hgt
      push Not at hgt
      exact ha'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hb_avg : (W'_s.card : ℝ)⁻¹ * ∑ y ∈ W'_s, |v_s1 (bG - y) - v_s (bG - y)| ≤ bohrTau η / 16 := by
      have hneg_sum : ∑ y ∈ W'_s, |v_s1 (bG - y) - v_s (bG - y)| =
          ∑ y ∈ W'_s, |v_s1 (bG + y) - v_s (bG + y)| := by
        refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
        · intro y hy; exact hW'_sym y hy
        · intro y1 _ y2 _ h; exact neg_injective h
        · intro y hy; exact ⟨-y, hW'_sym y hy, neg_neg y⟩
        · intro y _; rw [sub_eq_add_neg bG y]
      rw [hneg_sum]
      by_contra hgt
      push Not at hgt
      exact hb'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    let goodA := W'_s.filter (fun y => |u_s1 (aG + y) - u_s (aG + y)| ≤ bohrTau η / 4)
    let goodB := W'_s.filter (fun y => |v_s1 (bG - y) - v_s (bG - y)| ≤ bohrTau η / 4)
    have hbadA_W : ((W'_s \ goodA).card : ℝ) ≤ (W'_s.card : ℝ) / 4 := by
      have h1 : ((W'_s \ goodA).card : ℝ) * (bohrTau η / 4) ≤
          ∑ y ∈ W'_s, |u_s1 (aG + y) - u_s (aG + y)| := by
        calc
          ((W'_s \ goodA).card : ℝ) * (bohrTau η / 4) = ∑ _y ∈ W'_s \ goodA, (bohrTau η / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ W'_s \ goodA, |u_s1 (aG + y) - u_s (aG + y)| := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            have hnot : ¬(|u_s1 (aG + y) - u_s (aG + y)| ≤ bohrTau η / 4) := by
              intro hle
              exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hle⟩)
            linarith
          _ ≤ ∑ y ∈ W'_s, |u_s1 (aG + y) - u_s (aG + y)| :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => abs_nonneg _)
      have h2 : ∑ y ∈ W'_s, |u_s1 (aG + y) - u_s (aG + y)| ≤ (W'_s.card : ℝ) * (bohrTau η / 16) := by
        have := mul_le_mul_of_nonneg_left ha_avg hWpos.le
        field_simp [hWpos.ne'] at this
        linarith
      have htau : 0 < bohrTau η := hη0
      nlinarith
    have hbadB_W : ((W'_s \ goodB).card : ℝ) ≤ (W'_s.card : ℝ) / 4 := by
      have h1 : ((W'_s \ goodB).card : ℝ) * (bohrTau η / 4) ≤
          ∑ y ∈ W'_s, |v_s1 (bG - y) - v_s (bG - y)| := by
        calc
          ((W'_s \ goodB).card : ℝ) * (bohrTau η / 4) = ∑ _y ∈ W'_s \ goodB, (bohrTau η / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ W'_s \ goodB, |v_s1 (bG - y) - v_s (bG - y)| := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            have hnot : ¬(|v_s1 (bG - y) - v_s (bG - y)| ≤ bohrTau η / 4) := by
              intro hle
              exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hle⟩)
            linarith
          _ ≤ ∑ y ∈ W'_s, |v_s1 (bG - y) - v_s (bG - y)| :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => abs_nonneg _)
      have h2 : ∑ y ∈ W'_s, |v_s1 (bG - y) - v_s (bG - y)| ≤ (W'_s.card : ℝ) * (bohrTau η / 16) := by
        have := mul_le_mul_of_nonneg_left hb_avg hWpos.le
        field_simp [hWpos.ne'] at this
        linarith
      have htau : 0 < bohrTau η := hη0
      nlinarith
    have hgood_card : (W'_s.card : ℝ) / 2 ≤ ((goodA ∩ goodB).card : ℝ) := by
      have hsub : W'_s ⊆ (goodA ∩ goodB) ∪ (W'_s \ goodA) ∪ (W'_s \ goodB) := by
        intro y hy
        by_cases h1 : y ∈ goodA
        · by_cases h2 : y ∈ goodB
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy, h1⟩))
      have hnat : W'_s.card ≤ (goodA ∩ goodB).card + (W'_s \ goodA).card + (W'_s \ goodB).card :=
        le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hR : (W'_s.card : ℝ) ≤ ((goodA ∩ goodB).card : ℝ) + ((W'_s \ goodA).card : ℝ) + ((W'_s \ goodB).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hconv_pt : ∀ y ∈ goodA ∩ goodB,
        (bohrTau η) ^ 2 / 4 ≤ u_s1 (aG + y) * v_s1 (((a + b : ℕ) : ZMod (2 * m)) - (aG + y)) := by
      intro y hy
      have hyA := Finset.mem_filter.mp (Finset.mem_inter.mp hy).1
      have hyB := Finset.mem_filter.mp (Finset.mem_inter.mp hy).2
      have hsmA := hshift_smooth fA (indSet_nonneg S_D m) (indSet_le_one S_D m) aG y hyA.1
      have hsmB := hshift_smooth fB (indSet_nonneg S_V m) (indSet_le_one S_V m) bG (-y) (hW'_sym y hyB.1)
      have hu_ge : bohrTau η / 2 ≤ u_s1 (aG + y) := by
        have h1 := (abs_le.mp hyA.2).1
        have h2 := (abs_le.mp hsmA).1
        linarith [ha'.1]
      have hv_ge : bohrTau η / 2 ≤ v_s1 (bG - y) := by
        have h1 := (abs_le.mp hyB.2).1
        have h2 := (abs_le.mp hsmB).1
        rw [← sub_eq_add_neg] at h2
        linarith [hb'.1]
      have hsub_eq : ((a + b : ℕ) : ZMod (2 * m)) - (aG + y) = bG - y := by
        dsimp only [aG, bG]; rw [Nat.cast_add]; abel
      rw [hsub_eq]
      have htau : 0 < bohrTau η := hη0
      nlinarith
    unfold convR avgR
    have hsum_lb :
        ((goodA ∩ goodB).card : ℝ) * ((bohrTau η) ^ 2 / 4) ≤
          ∑ z : ZMod (2 * m), u_s1 z * v_s1 (((a + b : ℕ) : ZMod (2 * m)) - z) := by
      have hinj : Function.Injective (fun y : ZMod (2 * m) => aG + y) := fun _ _ h => add_left_cancel h
      have himg_sum :
          ∑ z ∈ (goodA ∩ goodB).image (fun y => aG + y),
            u_s1 z * v_s1 (((a + b : ℕ) : ZMod (2 * m)) - z) =
          ∑ y ∈ goodA ∩ goodB,
            u_s1 (aG + y) * v_s1 (((a + b : ℕ) : ZMod (2 * m)) - (aG + y)) :=
        Finset.sum_image (fun _ _ _ _ h => hinj h)
      calc
        ((goodA ∩ goodB).card : ℝ) * ((bohrTau η) ^ 2 / 4)
            = ∑ _y ∈ goodA ∩ goodB, ((bohrTau η) ^ 2 / 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ goodA ∩ goodB,
              u_s1 (aG + y) * v_s1 (((a + b : ℕ) : ZMod (2 * m)) - (aG + y)) :=
            Finset.sum_le_sum hconv_pt
        _ = ∑ z ∈ (goodA ∩ goodB).image (fun y => aG + y),
              u_s1 z * v_s1 (((a + b : ℕ) : ZMod (2 * m)) - z) := himg_sum.symm
        _ ≤ ∑ z : ZMod (2 * m), u_s1 z * v_s1 (((a + b : ℕ) : ZMod (2 * m)) - z) :=
            Finset.sum_le_univ_sum_of_nonneg (fun z =>
              mul_nonneg (convR_nonneg (indSet_nonneg S_D m) (bohrMu_nonneg _) z)
                (convR_nonneg (indSet_nonneg S_V m) (bohrMu_nonneg _) _))
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := mul_le_mul_of_nonneg_left hsum_lb (inv_nonneg.mpr h2m_pos.le)
    have h2 : 2 * bohrThetaStep η s ≤
        (((2 * m : ℕ) : ℝ)⁻¹) * (((goodA ∩ goodB).card : ℝ) * ((bohrTau η) ^ 2 / 4)) := by
      unfold bohrThetaStep
      have htau_sq : 0 ≤ (bohrTau η) ^ 2 := sq_nonneg _
      have hvol_mul : bohrC η s * (bohrTau η) ^ 2 / 8 ≤
          ((W'_s.card : ℝ) / ((2 * m : ℕ) : ℝ)) * (bohrTau η) ^ 2 / 8 := by
        nlinarith [hW'_vol]
      have hhalf_mul : ((W'_s.card : ℝ) / ((2 * m : ℕ) : ℝ)) * ((bohrTau η) ^ 2 / 8) ≤
          (((2 * m : ℕ) : ℝ)⁻¹) * (((goodA ∩ goodB).card : ℝ) * ((bohrTau η) ^ 2 / 4)) := by
        have heq1 : ((W'_s.card : ℝ) / ((2 * m : ℕ) : ℝ)) * ((bohrTau η) ^ 2 / 8) =
            (((2 * m : ℕ) : ℝ)⁻¹) * (((W'_s.card : ℝ) / 2) * ((bohrTau η) ^ 2 / 4)) := by ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgood_card (by positivity))
          (inv_nonneg.mpr h2m_pos.le)
      linarith
    exact le_trans h2 h1
  let Miss : Finset ℕ := ((A_tilde + B_tilde).filter (· < m)) \ popularSumset S_D S_V (bohrTheta η) m
  have hMiss_le : (Miss.card : ℝ) ≤ η * (m : ℝ) := by
    have hθs_pos : 0 < bohrThetaStep η s := bohrThetaStep_pos hη0 hη1 s
    have hθ_le : bohrTheta η ≤ 2 * bohrThetaStep η s := bohrTheta_le_two_step hη0 hη1 hs_lt.le
    have hpt_sq : ∀ n ∈ Miss,
        (bohrThetaStep η s) ^ 2 ≤
          (convR fA fB (n : ZMod (2 * m)) - convR u_s1 v_s1 (n : ZMod (2 * m))) ^ 2 := by
      intro n hn
      have hn_sum : n ∈ (A_tilde + B_tilde).filter (· < m) := (Finset.mem_sdiff.mp hn).1
      have hn_notpop : n ∉ popularSumset S_D S_V (bohrTheta η) m := (Finset.mem_sdiff.mp hn).2
      have hn_lt : n < m := (Finset.mem_filter.mp hn_sum).2
      have hlow_uv := hconv_lower n hn_sum
      have hrep_lt : (sumRepNat S_D S_V n : ℝ) < bohrTheta η * (m : ℝ) := by
        by_contra hge
        push Not at hge
        exact hn_notpop (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, hge⟩)
      have hconv_eq := convR_indSet_eq_sumRepNat m hm S_D S_V hSD hSV n hn_lt
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hconv_lt : convR fA fB (n : ZMod (2 * m)) < bohrThetaStep η s := by
        rw [show convR fA fB (n : ZMod (2 * m)) = (sumRepNat S_D S_V n : ℝ) / (2 * (m : ℝ)) from hconv_eq]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
        nlinarith
      have hdiff_ge : bohrThetaStep η s ≤ convR u_s1 v_s1 (n : ZMod (2 * m)) - convR fA fB (n : ZMod (2 * m)) := by
        linarith
      nlinarith
    have hcheb : ((Miss.card : ℝ) / (2 * (m : ℝ))) * (bohrThetaStep η s) ^ 2 ≤
        l2SqR (fun x => convR fA fB x - convR u_s1 v_s1 x) := by
      unfold l2SqR avgR
      have hinj : Set.InjOn (fun n : ℕ => (n : ZMod (2 * m))) Miss := by
        intro n1 hn1 n2 hn2 h
        have h1 : n1 < 2 * m := by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn1).1).2; omega
        have h2 : n2 < 2 * m := by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn2).1).2; omega
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      have hsum_le :
          (Miss.card : ℝ) * (bohrThetaStep η s) ^ 2 ≤
            ∑ x : ZMod (2 * m), (convR fA fB x - convR u_s1 v_s1 x) ^ 2 := by
        calc
          (Miss.card : ℝ) * (bohrThetaStep η s) ^ 2 = ∑ _n ∈ Miss, (bohrThetaStep η s) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ Miss, (convR fA fB (n : ZMod (2 * m)) - convR u_s1 v_s1 (n : ZMod (2 * m))) ^ 2 :=
            Finset.sum_le_sum hpt_sq
          _ = ∑ x ∈ Miss.image (fun n : ℕ => (n : ZMod (2 * m))),
                (convR fA fB x - convR u_s1 v_s1 x) ^ 2 :=
            (Finset.sum_image
              (f := fun x : ZMod (2 * m) => (convR fA fB x - convR u_s1 v_s1 x) ^ 2) hinj).symm
          _ ≤ ∑ x : ZMod (2 * m), (convR fA fB x - convR u_s1 v_s1 x) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [hcast]
      have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h2m_pos.le)
      linarith [show (Miss.card : ℝ) / (2 * (m : ℝ)) * (bohrThetaStep η s) ^ 2 =
        (2 * (m : ℝ))⁻¹ * ((Miss.card : ℝ) * (bohrThetaStep η s) ^ 2) by ring]
    have hcomb := le_trans hcheb hconv_l2
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    have hmul : (Miss.card : ℝ) * (bohrThetaStep η s) ^ 2 ≤
        (2 * (m : ℝ)) * ((bohrDelta' η) ^ 2 * (bohrThetaStep η s) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hcomb h2m_pos.le
      have hsimp : 2 * (m : ℝ) * ((Miss.card : ℝ) / (2 * (m : ℝ)) * (bohrThetaStep η s) ^ 2) =
          (Miss.card : ℝ) * (bohrThetaStep η s) ^ 2 := by field_simp [h2m_pos.ne']
      rw [mul_pow] at h1
      linarith
    have hcancel : (Miss.card : ℝ) ≤ 2 * (bohrDelta' η) ^ 2 * (m : ℝ) := by
      have hpos_sq : 0 < (bohrThetaStep η s) ^ 2 := sq_pos_of_pos hθs_pos
      nlinarith
    unfold bohrDelta' at hcancel
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hpop_lb :
      ((((A_tilde + B_tilde).filter (· < m)).card : ℝ) - η * (m : ℝ)) ≤
        ((popularSumset S_D S_V (bohrTheta η) m).card : ℝ) := by
    have hsub : (A_tilde + B_tilde).filter (· < m) ⊆
        popularSumset S_D S_V (bohrTheta η) m ∪ Miss := by
      intro n hn
      by_cases hp : n ∈ popularSumset S_D S_V (bohrTheta η) m
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn, hp⟩)
    have hnat : ((A_tilde + B_tilde).filter (· < m)).card ≤
        (popularSumset S_D S_V (bohrTheta η) m).card + Miss.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hR : (((A_tilde + B_tilde).filter (· < m)).card : ℝ) ≤
        ((popularSumset S_D S_V (bohrTheta η) m).card : ℝ) + (Miss.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  exact ⟨A_tilde, B_tilde, hA_sub, hB_sub, hA_pref, hB_pref, hpop_lb⟩

/-!
# Part 4: End-to-End Theorem 1D (`popular_sumset_kneser_mann`)

Wires Link 4a (`bohr_popular_sumset_reduction`), Link 4b (`maximal_shift_zero_error`),
and Link 4c (`exact_finite_mann_kneser`) into a single self-contained theorem on `[0, m)`.
-/

/-- Explicit Bohr error parameter `η_Bohr(δ, ρ) ∈ (0, 1/16]` for Theorem 1D. -/
noncomputable def bohrEta1D (δ ρ : ℝ) : ℝ :=
  min (min (ρ ^ 2 / 16) (δ ^ 2 / 128)) (min (min (ρ / 4) (δ / 16)) (1 / 16))

lemma bohrEta1D_pos {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) : 0 < bohrEta1D δ ρ := by
  unfold bohrEta1D
  exact lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (by norm_num))

lemma bohrEta1D_lt_quarter (δ ρ : ℝ) : bohrEta1D δ ρ < 1 / 4 := by
  have h1 : bohrEta1D δ ρ ≤ 1 / 16 := le_trans (min_le_right _ _) (min_le_right _ _)
  linarith

/-- **Crowning Theorem 1D (`popular_sumset_kneser_mann`)**:
Given noisy prefix lower bounds `|S_D ∩ [0, r)| ≥ β r - ε m` and `|S_V ∩ [0, r)| ≥ γ r - ε m`
with `ε = bohrEta1D δ ρ` and a Kneser-Mann threshold `α + δ / 2 ≤ θ₂ ≤ 1` at shifted rates
`(β - ρ, γ - ρ)`, the `θ * m`-popular sumset (with explicit `m`-independent `θ = bohrTheta (bohrEta1D δ ρ)`)
satisfies `|(S_D +_θ S_V) ∩ [0, m)| ≥ (α + δ / 8) * m`. -/
theorem popular_sumset_kneser_mann (m : ℕ) (hm : 1 ≤ m)
    (α β γ δ ρ θ₂ : ℝ) (hα0 : 0 ≤ α) (hδ0 : 0 < δ) (hρ0 : 0 < ρ)
    (hβρ : ρ < β) (hγρ : ρ < γ)
    (hθ₂_lo : α + δ / 2 ≤ θ₂) (hθ₂_hi : θ₂ ≤ 1)
    (hθ₂_kneser : ∀ D : ℕ, 2 ≤ D →
      θ₂ ≤ ((⌈(β - ρ) * (D : ℝ)⌉₊ : ℝ) + (⌈(γ - ρ) * (D : ℝ)⌉₊ : ℝ) - 1) / (D : ℝ))
    (S_D S_V : Finset ℕ) (hSD : ∀ a ∈ S_D, a < m) (hSV : ∀ b ∈ S_V, b < m)
    (hSD_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      β * (r : ℝ) - bohrEta1D δ ρ * (m : ℝ) ≤ ((S_D.filter (· < r)).card : ℝ))
    (hSV_pref : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      γ * (r : ℝ) - bohrEta1D δ ρ * (m : ℝ) ≤ ((S_V.filter (· < r)).card : ℝ)) :
    (α + δ / 8) * (m : ℝ) ≤
      ((popularSumset S_D S_V (bohrTheta (bohrEta1D δ ρ)) m).card : ℝ) := by
  set η := bohrEta1D δ ρ
  have hη0 : 0 < η := bohrEta1D_pos hδ0 hρ0
  have hη1 : η < 1 / 4 := bohrEta1D_lt_quarter δ ρ
  have hη_ρ2 : η ≤ ρ ^ 2 / 16 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_δ2 : η ≤ δ ^ 2 / 128 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη_ρ4 : η ≤ ρ / 4 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hη_δ16 : η ≤ δ / 16 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hη_16 : η ≤ 1 / 16 := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Step 1: Link 4a (Bohr-Set Regularity Reduction)
  obtain ⟨A_tilde, B_tilde, _hAt_sub, _hBt_sub, hAt_pref, hBt_pref, hpop_lb⟩ :=
    bohr_popular_sumset_reduction hη0 hη1 m hm β γ η S_D S_V hSD hSV hSD_pref hSV_pref
  -- Step 2: Link 4b (Maximal-Shift Additive-Error Elimination)
  set ε₁ : ℝ := η + η
  have hε₁_pos : 0 < ε₁ := by linarith
  have hsqrt_ρ : Real.sqrt ε₁ ≤ ρ / 2 := by
    have hsq : ε₁ ≤ (ρ / 2) ^ 2 := by nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith : 0 ≤ ρ / 2)] at h1
  have hsqrt_δ : Real.sqrt ε₁ ≤ δ / 8 := by
    have hsq : ε₁ ≤ (δ / 8) ^ 2 := by nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith : 0 ≤ δ / 8)] at h1
  have hsqrt_half : 2 * Real.sqrt ε₁ < 1 := by
    have hsq : ε₁ < (1 / 2) ^ 2 := by linarith
    have h1 := Real.sqrt_lt_sqrt hε₁_pos.le hsq
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    linarith
  have hβ2_ge : β - ρ ≤ (β - η) - Real.sqrt ε₁ := by linarith
  have hγ2_ge : γ - ρ ≤ (γ - η) - Real.sqrt ε₁ := by linarith
  have hβ2_pos : 0 < (β - η) - Real.sqrt ε₁ := by linarith
  have hγ2_pos : 0 < (γ - η) - Real.sqrt ε₁ := by linarith
  obtain ⟨r₀, s₀, A_star, B_star, hr0_bd, hs0_bd, hm'1, hAs_sub, hBs_sub, h0As, h0Bs,
    hAs_pref, hBs_pref, hsum_le⟩ :=
    maximal_shift_zero_error m hm A_tilde B_tilde (β - η) (γ - η) ε₁ hε₁_pos
      hβ2_pos hγ2_pos hsqrt_half hAt_pref hBt_pref
  -- Step 3: Link 4c (Exact Finite-Scale Mann-Kneser)
  set m' : ℕ := m - r₀ - s₀
  have hAs_pref_ρ : ∀ r : ℕ, 1 ≤ r → r ≤ m' →
      (β - ρ) * (r : ℝ) ≤ ((A_star.filter (· < r)).card : ℝ) := by
    intro r hr1 hrm'
    have h1 := hAs_pref r hr1 hrm'
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hBs_pref_ρ : ∀ r : ℕ, 1 ≤ r → r ≤ m' →
      (γ - ρ) * (r : ℝ) ≤ ((B_star.filter (· < r)).card : ℝ) := by
    intro r hr1 hrm'
    have h1 := hBs_pref r hr1 hrm'
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hmann := exact_finite_mann_kneser m' hm'1 (β - ρ) (γ - ρ) θ₂ hθ₂_hi
    A_star B_star hAs_sub hBs_sub h0As h0Bs hAs_pref_ρ hBs_pref_ρ hθ₂_kneser
  -- Final arithmetic chain
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hrs_le_m : r₀ + s₀ ≤ m := by omega
  have hm'_cast : (m' : ℝ) = (m : ℝ) - (r₀ : ℝ) - (s₀ : ℝ) := by
    have h1 : m' + (r₀ + s₀) = m := by omega
    have h2 : (m' : ℝ) + ((r₀ : ℝ) + (s₀ : ℝ)) = (m : ℝ) := by exact_mod_cast h1
    linarith
  have hm'_lb : (1 - δ / 4) * (m : ℝ) ≤ (m' : ℝ) := by
    have hr0_δ : (r₀ : ℝ) ≤ (δ / 8) * (m : ℝ) := by nlinarith
    have hs0_δ : (s₀ : ℝ) ≤ (δ / 8) * (m : ℝ) := by nlinarith
    linarith
  have hsum_leR : ((((A_star + B_star).filter (· < m')).card) : ℝ) ≤
      ((((A_tilde + B_tilde).filter (· < m)).card) : ℝ) := by exact_mod_cast hsum_le
  have hθ2_m' : (α + δ / 2) * ((1 - δ / 4) * (m : ℝ)) ≤ θ₂ * (m' : ℝ) := by
    have hpos_m' : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
    have h1 : (α + δ / 2) * (m' : ℝ) ≤ θ₂ * (m' : ℝ) :=
      mul_le_mul_of_nonneg_right hθ₂_lo hpos_m'
    have h2 : (α + δ / 2) * ((1 - δ / 4) * (m : ℝ)) ≤ (α + δ / 2) * (m' : ℝ) :=
      mul_le_mul_of_nonneg_left hm'_lb (by linarith)
    exact le_trans h2 h1
  have hfinal_coeff : (α + δ / 8) * (m : ℝ) ≤ (α + δ / 2) * ((1 - δ / 4) * (m : ℝ)) - η * (m : ℝ) := by
    have hαδ_le1 : α + δ / 2 ≤ 1 := le_trans hθ₂_lo hθ₂_hi
    nlinarith
  linarith

end CharpKneserGMT.FiniteDysonMannBohr
