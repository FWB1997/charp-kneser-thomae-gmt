import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# Weighted Greedy Subgroup Extraction, σ-Shrinking Intersection, and Valuation Echelon Spillover

This standalone module provides:
- **Part 1**: The truncated power series ring `TruncRing F m` (`F[t]/(t^m)`) with `truncProj`,
  `ballTR`, `addSubgroupToZModSubmodule`, `valIndex`, together with Link 1 Steps 3-4:
  `weighted_greedy_subgroup_extraction` (via finite Madiman submodularity and weighted
  Cauchy-Schwarz) and `coset_cs_pair_count`.
- **Part 2**: Link 2 — `sigma_shrinking_greedy_intersection` via exact subgroup fiber-counting
  (First Isomorphism Theorem).
- **Part 3**: Link 3 — Ultrametric valuation-filtration cardinality (`valuation_filtration_card`,
  `valuation_filtration_proj_card`), tree-branching upper bound (`tree_branching_valuation_lb`),
  and echelon spillover bound (`echelon_spillover_bound`) over `TruncRing (ZMod p) m`.
-/

namespace CharpKneserGMT.GreedyAndValuationEchelon

open scoped BigOperators Pointwise Classical

/-!
## Part 1A: Truncated Local Ring `TruncRing F m` (`F[t]/(t^m)`)
-/

/-- The truncated power series ring `F[t]/(t^m)`, represented directly by its coefficient vector
of length `m`. -/
@[ext]
structure TruncRing (F : Type*) (m : ℕ) where
  coeff : Fin m → F

namespace TruncRing

variable {F : Type*} {m : ℕ}

/-- Equivalence between `TruncRing F m` and `Fin m → F`. -/
def equivFun : TruncRing F m ≃ (Fin m → F) where
  toFun := coeff
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [DecidableEq F] : DecidableEq (TruncRing F m) :=
  fun a b => decidable_of_iff (a.coeff = b.coeff)
    ⟨fun h => TruncRing.ext h, fun h => congrArg coeff h⟩

instance [Fintype F] : Fintype (TruncRing F m) :=
  Fintype.ofEquiv (Fin m → F) equivFun.symm

@[simp]
theorem card_truncRing [Fintype F] :
    Fintype.card (TruncRing F m) = (Fintype.card F) ^ m := by
  rw [Fintype.card_congr equivFun, Fintype.card_fun, Fintype.card_fin]

section AdditiveAndSMul

instance [Zero F] : Zero (TruncRing F m) := ⟨⟨fun _ => 0⟩⟩
instance [Add F] : Add (TruncRing F m) := ⟨fun a b => ⟨fun i => a.coeff i + b.coeff i⟩⟩
instance [Neg F] : Neg (TruncRing F m) := ⟨fun a => ⟨fun i => -a.coeff i⟩⟩
instance [Sub F] : Sub (TruncRing F m) := ⟨fun a b => ⟨fun i => a.coeff i - b.coeff i⟩⟩
instance {R : Type*} [SMul R F] : SMul R (TruncRing F m) :=
  ⟨fun r a => ⟨fun i => r • a.coeff i⟩⟩

@[simp] theorem zero_coeff [Zero F] (i : Fin m) : (0 : TruncRing F m).coeff i = 0 := rfl
@[simp] theorem add_coeff [Add F] (a b : TruncRing F m) (i : Fin m) :
    (a + b).coeff i = a.coeff i + b.coeff i := rfl
@[simp] theorem neg_coeff [Neg F] (a : TruncRing F m) (i : Fin m) :
    (-a).coeff i = -a.coeff i := rfl
@[simp] theorem sub_coeff [Sub F] (a b : TruncRing F m) (i : Fin m) :
    (a - b).coeff i = a.coeff i - b.coeff i := rfl
@[simp] theorem smul_coeff {R : Type*} [SMul R F] (r : R) (a : TruncRing F m) (i : Fin m) :
    (r • a).coeff i = r • a.coeff i := rfl

instance [AddCommMonoid F] : AddCommMonoid (TruncRing F m) where
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  nsmul n a := ⟨fun i => n • a.coeff i⟩
  nsmul_zero a := by ext i; exact zero_nsmul _
  nsmul_succ n a := by ext i; exact succ_nsmul _ _
  add_comm a b := by ext i; exact add_comm _ _

instance [AddCommGroup F] : AddCommGroup (TruncRing F m) where
  neg_add_cancel a := by ext i; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg _ _
  zsmul z a := ⟨fun i => z • a.coeff i⟩
  zsmul_zero' a := by ext i; exact zero_zsmul _
  zsmul_succ' n a := by ext i; exact SubNegMonoid.zsmul_succ' n (a.coeff i)
  zsmul_neg' n a := by ext i; exact SubNegMonoid.zsmul_neg' n (a.coeff i)

@[simp]
theorem sum_coeff {ι : Type*} [AddCommMonoid F] (s : Finset ι) (f : ι → TruncRing F m)
    (i : Fin m) :
    (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance {R : Type*} [Semiring R] [AddCommMonoid F] [Module R F] :
    Module R (TruncRing F m) where
  one_smul a := by ext i; exact one_smul R _
  mul_smul r s a := by ext i; exact mul_smul r s _
  smul_zero r := by ext i; exact smul_zero r
  smul_add r a b := by ext i; exact smul_add r _ _
  add_smul r s a := by ext i; exact add_smul r s _
  zero_smul a := by ext i; exact zero_smul R _

instance {R S : Type*} [SMul R F] [SMul S F] [SMulCommClass R S F] :
    SMulCommClass R S (TruncRing F m) where
  smul_comm r s a := by ext i; exact smul_comm r s (a.coeff i)

instance {R S : Type*} [SMul R S] [SMul R F] [SMul S F] [IsScalarTower R S F] :
    IsScalarTower R S (TruncRing F m) where
  smul_assoc r s a := by ext i; exact smul_assoc r s (a.coeff i)

/-- Linear equivalence between `TruncRing F m` and `Fin m → F`. -/
def linearEquivFun (R : Type*) [Semiring R] [AddCommMonoid F] [Module R F] :
    TruncRing F m ≃ₗ[R] (Fin m → F) where
  toFun := coeff
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end AdditiveAndSMul

section RingStructure

variable [CommRing F]

instance : One (TruncRing F m) :=
  ⟨⟨fun k => if k.1 = 0 then 1 else 0⟩⟩

instance : Mul (TruncRing F m) :=
  ⟨fun a b => ⟨fun k =>
    ∑ i : Fin (k.1 + 1),
      a.coeff ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ *
      b.coeff ⟨k.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩⟩⟩

@[simp]
theorem one_coeff (k : Fin m) :
    (1 : TruncRing F m).coeff k = if k.1 = 0 then 1 else 0 := rfl

@[simp]
theorem mul_coeff (a b : TruncRing F m) (k : Fin m) :
    (a * b).coeff k =
      ∑ i : Fin (k.1 + 1),
        a.coeff ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ *
        b.coeff ⟨k.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ := rfl

/-- Embed `TruncRing F m` as a polynomial of degree `< m` to derive ring axioms cleanly. -/
noncomputable def toPoly (a : TruncRing F m) : Polynomial F :=
  ∑ i : Fin m, Polynomial.monomial i.1 (a.coeff i)

theorem toPoly_coeff (a : TruncRing F m) (k : ℕ) :
    (toPoly a).coeff k = if h : k < m then a.coeff ⟨k, h⟩ else 0 := by
  classical
  unfold toPoly
  have hsum : (∑ i : Fin m, Polynomial.monomial i.1 (a.coeff i)).coeff k =
      ∑ i : Fin m, (Polynomial.monomial i.1 (a.coeff i)).coeff k :=
    map_sum (Polynomial.lcoeff F k) _ _
  rw [hsum]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      have hne : b.1 ≠ k := fun h1 => hb (Fin.ext h1)
      simp [hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro b _
    have hne : b.1 ≠ k := fun h1 => h (h1 ▸ b.2)
    simp [hne]

theorem toPoly_mul_coeff (a b : TruncRing F m) (k : Fin m) :
    (toPoly a * toPoly b).coeff k.1 = (a * b).coeff k := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (toPoly a).coeff i * (toPoly b).coeff j)]
  rw [mul_coeff, ← Fin.sum_univ_eq_sum_range
    (fun i => (toPoly a).coeff i * (toPoly b).coeff (k.1 - i))]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : i.1 < m := Nat.lt_of_lt_of_le i.2 k.2
  have h2 : k.1 - i.1 < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2
  simp [toPoly_coeff, h1, h2]

theorem poly_mul_coeff_congr {P₁ P₂ Q₁ Q₂ : Polynomial F} {k : ℕ}
    (hP : ∀ j ≤ k, P₁.coeff j = P₂.coeff j)
    (hQ : ∀ j ≤ k, Q₁.coeff j = Q₂.coeff j) :
    (P₁ * Q₁).coeff k = (P₂ * Q₂).coeff k := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx1 : x.1 ≤ k := (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right x.1 x.2)
  have hx2 : x.2 ≤ k := (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left x.2 x.1)
  rw [hP x.1 hx1, hQ x.2 hx2]

instance : CommRing (TruncRing F m) where
  mul_assoc a b c := by
    ext k
    rw [← toPoly_mul_coeff (a * b) c k, ← toPoly_mul_coeff a (b * c) k]
    have h1 : (toPoly (a * b) * toPoly c).coeff k.1 =
        ((toPoly a * toPoly b) * toPoly c).coeff k.1 := by
      apply poly_mul_coeff_congr
      · intro j hj
        have hjm : j < m := lt_of_le_of_lt hj k.2
        rw [toPoly_coeff]
        simp only [hjm, ↓reduceDIte]
        exact (toPoly_mul_coeff a b ⟨j, hjm⟩).symm
      · intro _ _; rfl
    have h2 : (toPoly a * toPoly (b * c)).coeff k.1 =
        (toPoly a * (toPoly b * toPoly c)).coeff k.1 := by
      apply poly_mul_coeff_congr
      · intro _ _; rfl
      · intro j hj
        have hjm : j < m := lt_of_le_of_lt hj k.2
        rw [toPoly_coeff]
        simp only [hjm, ↓reduceDIte]
        exact (toPoly_mul_coeff b c ⟨j, hjm⟩).symm
    rw [h1, h2, mul_assoc]
  zero_mul a := by
    ext k; simp [mul_coeff]
  mul_zero a := by
    ext k; simp [mul_coeff]
  one_mul a := by
    ext k
    simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single (0 : Fin (k.1 + 1))]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  mul_one a := by
    ext k
    simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single ⟨k.1, Nat.lt_succ_self k.1⟩]
    · simp
    · intro i _ hne
      have hsub : k.1 - i.1 ≠ 0 := by
        intro h
        have hi : i.1 ≤ k.1 := Nat.lt_succ_iff.mp i.2
        have heq : i.1 = k.1 := by omega
        exact hne (Fin.ext heq)
      simp [hsub]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  left_distrib a b c := by
    ext k
    simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext k
    simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  mul_comm a b := by
    ext k
    rw [← toPoly_mul_coeff a b k, ← toPoly_mul_coeff b a k, mul_comm]

instance {R : Type*} [Semiring R] [Module R F] [SMulCommClass R F F] :
    SMulCommClass R (TruncRing F m) (TruncRing F m) where
  smul_comm r a b := by
    ext k
    simp only [smul_eq_mul, smul_coeff, mul_coeff, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm r (a.coeff ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)
      (b.coeff ⟨k.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)

instance {R : Type*} [Semiring R] [Module R F] [IsScalarTower R F F] :
    IsScalarTower R (TruncRing F m) (TruncRing F m) where
  smul_assoc r a b := by
    ext k
    simp only [smul_eq_mul, smul_coeff, mul_coeff, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_assoc r (a.coeff ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)
      (b.coeff ⟨k.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)

/-- If `a` vanishes on indices `< r` and `b` vanishes on indices `< s`, then `a * b` vanishes on
all indices `< r + s`. -/
theorem mul_coeff_eq_zero_of_lt {a b : TruncRing F m} {r s : ℕ}
    (ha : ∀ j : Fin m, j.1 < r → a.coeff j = 0)
    (hb : ∀ j : Fin m, j.1 < s → b.coeff j = 0)
    {k : Fin m} (hk : k.1 < r + s) :
    (a * b).coeff k = 0 := by
  rw [mul_coeff]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i.1 < r
  · rw [ha ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ hi, zero_mul]
  · have hsub : k.1 - i.1 < s := by omega
    rw [hb ⟨k.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ hsub, mul_zero]

/-- If `n` has zero constant term, then `(n ^ k).coeff j = 0` for all `j < k`. -/
theorem pow_coeff_eq_zero_of_lt {n : TruncRing F m}
    (hn : ∀ j : Fin m, j.1 = 0 → n.coeff j = 0) :
    ∀ k : ℕ, ∀ j : Fin m, j.1 < k → (n ^ k).coeff j = 0
  | 0, _, hj => by omega
  | k + 1, j, hj => by
    rw [pow_succ]
    apply mul_coeff_eq_zero_of_lt (r := k) (s := 1)
    · exact pow_coeff_eq_zero_of_lt hn k
    · intro t ht; exact hn t (by omega)
    · exact hj

/-- If `n` has zero constant term, then `n ^ m = 0` in `TruncRing F m`. -/
theorem pow_eq_zero_of_coeff_zero_eq_zero {n : TruncRing F m}
    (hn : ∀ j : Fin m, j.1 = 0 → n.coeff j = 0) :
    n ^ m = 0 := by
  ext j
  exact pow_coeff_eq_zero_of_lt hn m j j.2

end RingStructure

/-- Exact unit criterion in `TruncRing F m`: `x` is a unit iff its constant term is nonzero. -/
theorem unit_iff_coeff_zero_ne_zero [Field F] (hm : 0 < m) (x : TruncRing F m) :
    IsUnit x ↔ x.coeff ⟨0, hm⟩ ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg (fun z : TruncRing F m => z.coeff ⟨0, hm⟩) u.val_inv
    simp only [mul_coeff, one_coeff, ↓reduceIte] at h1
    rw [Fin.sum_univ_one] at h1
    simp only [Fin.val_zero, Nat.sub_zero] at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    let c : F := x.coeff ⟨0, hm⟩
    let n : TruncRing F m := 1 - c⁻¹ • x
    have hn0 : ∀ j : Fin m, j.1 = 0 → n.coeff j = 0 := by
      intro j hj
      have hj0 : j = ⟨0, hm⟩ := Fin.ext hj
      subst hj0
      simp only [n, sub_coeff, one_coeff, ↓reduceIte, smul_coeff, smul_eq_mul]
      rw [inv_mul_cancel₀ h0, sub_self]
    have hnm : n ^ m = 0 := pow_eq_zero_of_coeff_zero_eq_zero hn0
    let s : TruncRing F m := ∑ k ∈ Finset.range m, n ^ k
    have hgeom : (1 - n) * s = 1 := by
      have h1 := mul_geom_sum n m
      rw [hnm, zero_sub] at h1
      have hneg : -((1 - n) * s) = (n - 1) * s := by ring
      rw [← hneg] at h1
      exact neg_inj.mp h1
    have hx_eq : x = c • (1 - n) := by
      ext j
      simp only [n, sub_coeff, smul_coeff, smul_eq_mul]
      field_simp [c, h0]
      ring
    refine isUnit_iff_exists_inv.mpr ⟨c⁻¹ • s, ?_⟩
    calc
      x * (c⁻¹ • s) = (c • (1 - n)) * (c⁻¹ • s) := by rw [hx_eq]
      _ = (c * c⁻¹) • ((1 - n) * s) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 1 := by rw [mul_inv_cancel₀ h0, one_smul, hgeom]

section ProjectionBallSubmoduleAndValuation

/-- Exact prefix projection ring homomorphism `TruncRing F m →+* TruncRing F r` for `r ≤ m`. -/
def truncProj [CommRing F] (r : ℕ) (hr : r ≤ m) : TruncRing F m →+* TruncRing F r where
  toFun x := ⟨fun i => x.coeff ⟨i.1, lt_of_lt_of_le i.2 hr⟩⟩
  map_one' := by ext i; simp [one_coeff]
  map_mul' x y := by ext i; simp only [mul_coeff]
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

@[simp]
theorem truncProj_coeff [CommRing F] (r : ℕ) (hr : r ≤ m) (x : TruncRing F m) (i : Fin r) :
    (truncProj r hr x).coeff i = x.coeff ⟨i.1, lt_of_lt_of_le i.2 hr⟩ := rfl

theorem truncProj_smul {R : Type*} [CommRing F] [SMul R F] (r : ℕ) (hr : r ≤ m)
    (a : R) (x : TruncRing F m) :
    truncProj r hr (a • x) = a • truncProj r hr x := by
  ext i; rfl

theorem truncProj_surjective [CommRing F] (r : ℕ) (hr : r ≤ m) :
    Function.Surjective (truncProj (F := F) (m := m) r hr) := by
  intro y
  refine ⟨⟨fun i => if h : i.1 < r then y.coeff ⟨i.1, h⟩ else 0⟩, ?_⟩
  ext i
  simp [i.2]

theorem truncProj_comp [CommRing F] {r s : ℕ} (hrs : r ≤ s) (hsm : s ≤ m) (x : TruncRing F m) :
    truncProj r hrs (truncProj s hsm x) = truncProj r (le_trans hrs hsm) x := by
  ext i; rfl

/-- Ultrametric ball of level `r ≤ m` centered at `x` in `TruncRing F m`:
`ballTR r hr x = {y : TruncRing F m | truncProj r hr y = truncProj r hr x}`. -/
def ballTR [CommRing F] [Fintype F] [DecidableEq F] (r : ℕ) (hr : r ≤ m)
    (x : TruncRing F m) : Finset (TruncRing F m) :=
  Finset.univ.filter (fun y => truncProj r hr y = truncProj r hr x)

@[simp]
theorem mem_ballTR [CommRing F] [Fintype F] [DecidableEq F] (r : ℕ) (hr : r ≤ m)
    (x y : TruncRing F m) :
    y ∈ ballTR r hr x ↔ truncProj r hr y = truncProj r hr x := by
  simp [ballTR]

theorem card_ballTR [CommRing F] [Fintype F] [DecidableEq F] (r : ℕ) (hr : r ≤ m)
    (x : TruncRing F m) :
    (ballTR r hr x).card = (Fintype.card F) ^ (m - r) := by
  let e : {y : TruncRing F m // y ∈ ballTR r hr x} ≃ (Fin (m - r) → F) :=
    { toFun := fun y i => y.1.coeff ⟨r + i.1, by omega⟩
      invFun := fun f =>
        ⟨⟨fun j => if hj : j.1 < r then x.coeff j else f ⟨j.1 - r, by omega⟩⟩, by
          rw [mem_ballTR]
          ext i
          simp [truncProj_coeff, i.2]⟩
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        ext j
        by_cases hj : j.1 < r
        · have hproj := congrArg (fun z : TruncRing F r => z.coeff ⟨j.1, hj⟩)
            ((mem_ballTR r hr x y).mp hy)
          simp only [truncProj_coeff] at hproj
          simp only [hj, ↓reduceDIte, hproj]
        · simp [hj, Nat.add_sub_of_le (not_lt.mp hj)]
      right_inv := fun f => by
        ext i
        have hnot : ¬ (r + i.1 < r) := by omega
        simp [hnot] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- Every additive subgroup of `TruncRing F m` (over a characteristic-`p` ring) is automatically
a `ZMod p`-submodule. -/
def addSubgroupToZModSubmodule (p : ℕ) [Fact p.Prime] [AddCommGroup F] [Module (ZMod p) F]
    (H : AddSubgroup (TruncRing F m)) : Submodule (ZMod p) (TruncRing F m) where
  carrier := (H : Set (TruncRing F m))
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' := by
    intro c x hx
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have : NeZero p := ⟨hp⟩
    have hc : c = (c.val : ℕ) • (1 : ZMod p) := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have hsmul : c • x = c.val • x := by
      conv_lhs => rw [hc]
      rw [smul_assoc, one_smul]
    rw [hsmul]
    exact H.nsmul_mem hx c.val

@[simp]
theorem mem_addSubgroupToZModSubmodule (p : ℕ) [Fact p.Prime] [AddCommGroup F] [Module (ZMod p) F]
    (H : AddSubgroup (TruncRing F m)) (x : TruncRing F m) :
    x ∈ addSubgroupToZModSubmodule p H ↔ x ∈ H := Iff.rfl

theorem card_addSubgroupToZModSubmodule (p : ℕ) [Fact p.Prime] [AddCommGroup F] [Fintype F]
    [Module (ZMod p) F] (H : AddSubgroup (TruncRing F m)) :
    Fintype.card (addSubgroupToZModSubmodule p H) = Fintype.card H :=
  Fintype.card_congr (Equiv.refl _)

/-- Valuation index `valIndex x : ℕ` returning the least `k < m` with `x.coeff ⟨k, _⟩ ≠ 0`,
or `m` if `x = 0`. -/
def valIndex [Zero F] [DecidableEq F] (x : TruncRing F m) : ℕ :=
  if h : ∃ k : ℕ, ∃ hk : k < m, x.coeff ⟨k, hk⟩ ≠ 0 then Nat.find h else m

theorem valIndex_le [Zero F] [DecidableEq F] (x : TruncRing F m) : valIndex x ≤ m := by
  unfold valIndex
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

theorem valIndex_lt_iff_ne_zero [Zero F] [DecidableEq F] (x : TruncRing F m) :
    valIndex x < m ↔ x ≠ 0 := by
  unfold valIndex
  split_ifs with h
  · constructor
    · intro _ hx0
      rcases h with ⟨k, hk, hne⟩
      exact hne (by rw [hx0]; rfl)
    · intro _
      exact (Nat.find_spec h).1
  · constructor
    · intro hlt; exact (lt_irrefl m hlt).elim
    · intro hxne
      exfalso
      apply hxne
      ext k
      by_contra hne
      exact h ⟨k.1, k.2, hne⟩

theorem valIndex_eq_m_iff [Zero F] [DecidableEq F] (x : TruncRing F m) :
    valIndex x = m ↔ x = 0 := by
  have hle := valIndex_le x
  have hlt := valIndex_lt_iff_ne_zero x
  constructor
  · intro heq
    by_contra hne
    have := hlt.mpr hne
    omega
  · intro hx0
    by_contra hne
    have : valIndex x < m := lt_of_le_of_ne hle hne
    exact hlt.mp this hx0

@[simp]
theorem valIndex_zero [Zero F] [DecidableEq F] : valIndex (0 : TruncRing F m) = m :=
  (valIndex_eq_m_iff 0).mpr rfl

theorem coeff_eq_zero_of_lt_valIndex [Zero F] [DecidableEq F] (x : TruncRing F m)
    {j : Fin m} (hj : j.1 < valIndex x) :
    x.coeff j = 0 := by
  unfold valIndex at hj
  split_ifs at hj with h
  · by_contra hne
    exact Nat.find_min h hj ⟨j.2, hne⟩
  · by_contra hne
    exact h ⟨j.1, j.2, hne⟩

theorem coeff_valIndex_ne_zero [Zero F] [DecidableEq F] {x : TruncRing F m} (hx : x ≠ 0) :
    x.coeff ⟨valIndex x, (valIndex_lt_iff_ne_zero x).mpr hx⟩ ≠ 0 := by
  have hex : ∃ k : ℕ, ∃ hk : k < m, x.coeff ⟨k, hk⟩ ≠ 0 := by
    by_contra h
    exact ((valIndex_lt_iff_ne_zero x).not.mp (by unfold valIndex; simp [h])) hx
  have hval : valIndex x = Nat.find hex := by unfold valIndex; simp [hex]
  have hspec := Nat.find_spec hex
  convert hspec.2 using 2
  exact Fin.ext hval

theorem valIndex_le_of_coeff_ne_zero [Zero F] [DecidableEq F] {x : TruncRing F m}
    {j : Fin m} (hj : x.coeff j ≠ 0) :
    valIndex x ≤ j.1 := by
  by_contra h
  push Not at h
  exact hj (coeff_eq_zero_of_lt_valIndex x h)

theorem valIndex_eq_iff [Zero F] [DecidableEq F] {x : TruncRing F m} {k : ℕ} (hk : k < m) :
    valIndex x = k ↔ (∀ j : Fin m, j.1 < k → x.coeff j = 0) ∧ x.coeff ⟨k, hk⟩ ≠ 0 := by
  constructor
  · intro heq
    have hx : x ≠ 0 := (valIndex_lt_iff_ne_zero x).mp (heq ▸ hk)
    refine ⟨fun j hj => coeff_eq_zero_of_lt_valIndex x (heq ▸ hj), ?_⟩
    have hne := coeff_valIndex_ne_zero hx
    convert hne using 2
    exact Fin.ext heq.symm
  · rintro ⟨hzero, hne⟩
    have hle : valIndex x ≤ k := valIndex_le_of_coeff_ne_zero hne
    have hge : k ≤ valIndex x := by
      by_contra hlt
      push Not at hlt
      have hx : x ≠ 0 := (valIndex_lt_iff_ne_zero x).mp (lt_trans hlt hk)
      exact coeff_valIndex_ne_zero hx (hzero ⟨valIndex x, (valIndex_lt_iff_ne_zero x).mpr hx⟩ hlt)
    omega

theorem truncProj_eq_iff_valIndex_ge [CommRing F] [DecidableEq F] {r : ℕ} (hr : r ≤ m)
    (x y : TruncRing F m) :
    truncProj r hr x = truncProj r hr y ↔ r ≤ valIndex (x - y) := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hne : x - y ≠ 0 := (valIndex_lt_iff_ne_zero (x - y)).mp (lt_of_lt_of_le hlt hr)
    have hcoeff := coeff_valIndex_ne_zero hne
    have hproj := congrArg (fun z : TruncRing F r => z.coeff ⟨valIndex (x - y), hlt⟩) h
    simp only [truncProj_coeff] at hproj
    apply hcoeff
    simp only [sub_coeff, sub_eq_zero]
    exact hproj
  · intro hge
    ext i
    simp only [truncProj_coeff]
    have h0 := coeff_eq_zero_of_lt_valIndex (x - y) (j := ⟨i.1, lt_of_lt_of_le i.2 hr⟩)
      (lt_of_lt_of_le i.2 hge)
    simp only [sub_coeff, sub_eq_zero] at h0
    exact h0

theorem valIndex_truncProj [CommRing F] [DecidableEq F] {r : ℕ} (hr : r ≤ m)
    {x : TruncRing F m} (hx : valIndex x < r) :
    valIndex (truncProj r hr x) = valIndex x := by
  rw [valIndex_eq_iff hx]
  refine ⟨fun j hj => ?_, ?_⟩
  · exact coeff_eq_zero_of_lt_valIndex x (j := ⟨j.1, lt_of_lt_of_le j.2 hr⟩) hj
  · have hne : x ≠ 0 := (valIndex_lt_iff_ne_zero x).mp (lt_of_lt_of_le hx hr)
    exact coeff_valIndex_ne_zero hne

theorem truncProj_eq_zero_iff_valIndex_ge [CommRing F] [DecidableEq F] {r : ℕ} (hr : r ≤ m)
    (x : TruncRing F m) :
    truncProj r hr x = 0 ↔ r ≤ valIndex x := by
  have h := truncProj_eq_iff_valIndex_ge hr x 0
  simpa only [map_zero, sub_zero] using h

theorem valIndex_mul [CommRing F] [IsDomain F] [DecidableEq F]
    {x y : TruncRing F m} (h : valIndex x + valIndex y < m) :
    valIndex (x * y) = valIndex x + valIndex y := by
  set k := valIndex x
  set l := valIndex y
  have hk : k < m := by omega
  have hl : l < m := by omega
  have hx : x ≠ 0 := (valIndex_lt_iff_ne_zero x).mp hk
  have hy : y ≠ 0 := (valIndex_lt_iff_ne_zero y).mp hl
  rw [valIndex_eq_iff h]
  refine ⟨fun j hj => ?_, ?_⟩
  · exact mul_coeff_eq_zero_of_lt
      (fun t ht => coeff_eq_zero_of_lt_valIndex x ht)
      (fun t ht => coeff_eq_zero_of_lt_valIndex y ht) hj
  · rw [mul_coeff]
    rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le (Nat.le_add_right k l)⟩ : Fin (k + l + 1))]
    · have hsub : k + l - k = l := by omega
      have h1 : x.coeff ⟨k, hk⟩ ≠ 0 := coeff_valIndex_ne_zero hx
      have h2 : y.coeff ⟨k + l - k, by omega⟩ ≠ 0 := by
        convert coeff_valIndex_ne_zero hy using 2
        exact Fin.ext hsub
      exact mul_ne_zero h1 h2
    · intro i _ hi
      by_cases hik : i.1 < k
      · rw [coeff_eq_zero_of_lt_valIndex x hik, zero_mul]
      · have hgt : k < i.1 := lt_of_le_of_ne (not_lt.mp hik) (fun heq => hi (Fin.ext heq.symm))
        have hlt : k + l - i.1 < l := by omega
        rw [coeff_eq_zero_of_lt_valIndex y hlt, mul_zero]
    · intro habs; exact (habs (Finset.mem_univ _)).elim

end ProjectionBallSubmoduleAndValuation

end TruncRing

/-!
## Part 1B: Link 1 Step 3 — Finite Madiman Submodularity & Weighted Greedy Subgroup Extraction
-/

section FiniteEntropy

/-- Finite-distribution Shannon entropy `H(p) = - ∑ x, p x * log (p x)`. -/
noncomputable def finEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ x : α, if p x = 0 then 0 else p x * Real.log (p x)

private lemma finEntropy_eq_neg_sum {α : Type*} [Fintype α] (p : α → ℝ) :
    finEntropy p = - ∑ x : α, p x * Real.log (p x) := by
  unfold finEntropy
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with h
  · simp [h]
  · rfl

/-- Gibbs inequality (nonnegativity of Kullback-Leibler divergence) on a finite type. -/
theorem kl_div_nonneg {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsum : ∑ x : α, q x ≤ ∑ x : α, p x)
    (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) :
    0 ≤ ∑ x : α, p x * Real.log (p x / q x) := by
  have hpoint : ∀ x : α, p x - q x ≤ p x * Real.log (p x / q x) := by
    intro x
    by_cases hpx : p x = 0
    · simp only [hpx, zero_mul, zero_sub, neg_nonpos]
      exact hq x
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
      have hqx_pos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm (hsupp x hpx))
      have hratio_pos : 0 < q x / p x := div_pos hqx_pos hpx_pos
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hmul : p x * Real.log (q x / p x) ≤ p x * (q x / p x - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hpx_pos)
      have hrhs : p x * (q x / p x - 1) = q x - p x := by
        field_simp [hpx]
      have hlog_neg : Real.log (q x / p x) = - Real.log (p x / q x) := by
        rw [Real.log_div (ne_of_gt hqx_pos) (ne_of_gt hpx_pos),
            Real.log_div (ne_of_gt hpx_pos) (ne_of_gt hqx_pos)]
        ring
      rw [hlog_neg, hrhs] at hmul
      linarith
  have hsum_le : ∑ x : α, (p x - q x) ≤ ∑ x : α, p x * Real.log (p x / q x) :=
    Finset.sum_le_sum (fun x _ => hpoint x)
  rw [Finset.sum_sub_distrib] at hsum_le
  linarith

/-- Convolution of two functions on a finite additive abelian group. -/
def conv {G : Type*} [AddCommGroup G] [Fintype G] (p q : G → ℝ) : G → ℝ :=
  fun z => ∑ x : G, p x * q (z - x)

private lemma conv_nonneg {G : Type*} [AddCommGroup G] [Fintype G] {p q : G → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (z : G) :
    0 ≤ conv p q z :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (hq (z - x)))

private lemma conv_sum {G : Type*} [AddCommGroup G] [Fintype G] (p q : G → ℝ) :
    ∑ z : G, conv p q z = (∑ x : G, p x) * (∑ y : G, q y) := by
  simp only [conv]
  rw [Finset.sum_comm]
  calc
    ∑ x : G, ∑ z : G, p x * q (z - x)
        = ∑ x : G, p x * ∑ z : G, q (z - x) := by
          apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
    _ = ∑ x : G, p x * ∑ y : G, q y := by
          apply Finset.sum_congr rfl; intro x _
          congr 1
          exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
    _ = (∑ x : G, p x) * (∑ y : G, q y) := by
          rw [← Finset.sum_mul]

private lemma conv_sum_one {G : Type*} [AddCommGroup G] [Fintype G] {p q : G → ℝ}
    (hp : ∑ x : G, p x = 1) (hq : ∑ x : G, q x = 1) :
    ∑ z : G, conv p q z = 1 := by
  rw [conv_sum, hp, hq, mul_one]

private lemma conv_assoc {G : Type*} [AddCommGroup G] [Fintype G] (p q r : G → ℝ) :
    conv (conv p q) r = conv p (conv q r) := by
  funext s
  simp only [conv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ ?_
  intro y
  simp only [Equiv.subRight_apply]
  have hsub : s - y = s - x - (y - x) := by abel
  rw [hsub, mul_assoc]

private def madimanEquiv (G : Type*) [AddCommGroup G] : G × G × G ≃ G × G × G :=
  { toFun := fun t => (t.1 + t.2.1, t.1 + t.2.2, t.1 + t.2.1 + t.2.2)
    invFun := fun t => (t.1 + t.2.1 - t.2.2, t.2.2 - t.2.1, t.2.2 - t.1)
    left_inv := fun ⟨u, v, w⟩ => by ext <;> dsimp <;> abel
    right_inv := fun ⟨a, b, c⟩ => by ext <;> dsimp <;> abel }

private def madimanJoint {G : Type*} [AddCommGroup G] (pU pV pW : G → ℝ) : G × G × G → ℝ :=
  fun t => pU (t.1 + t.2.1 - t.2.2) * pV (t.2.2 - t.2.1) * pW (t.2.2 - t.1)

private lemma madimanJoint_equiv {G : Type*} [AddCommGroup G] (pU pV pW : G → ℝ)
    (t : G × G × G) :
    madimanJoint pU pV pW (madimanEquiv G t) = pU t.1 * pV t.2.1 * pW t.2.2 := by
  rcases t with ⟨u, v, w⟩
  have h1 : (u + v) + (u + w) - (u + v + w) = u := by abel
  have h2 : (u + v + w) - (u + w) = v := by abel
  have h3 : (u + v + w) - (u + v) = w := by abel
  change pU ((u + v) + (u + w) - (u + v + w)) * pV ((u + v + w) - (u + w)) *
      pW ((u + v + w) - (u + v)) = pU u * pV v * pW w
  rw [h1, h2, h3]

private lemma madimanJoint_sum_b {G : Type*} [AddCommGroup G] [Fintype G]
    (pU pV pW : G → ℝ) (a c : G) :
    ∑ b : G, madimanJoint pU pV pW (a, b, c) = conv pU pV a * pW (c - a) := by
  dsimp only [madimanJoint, conv]
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight (a - c)) _ _ ?_
  intro b
  change pU (a + b - c) * pV (c - b) * pW (c - a) =
    pU (b + (a - c)) * pV (a - (b + (a - c))) * pW (c - a)
  have h1 : a + b - c = b + (a - c) := by abel
  have h2 : c - b = a - (b + (a - c)) := by abel
  rw [h1, h2]

private lemma madimanJoint_sum_a {G : Type*} [AddCommGroup G] [Fintype G]
    (pU pV pW : G → ℝ) (b c : G) :
    ∑ a : G, madimanJoint pU pV pW (a, b, c) = conv pU pW b * pV (c - b) := by
  dsimp only [madimanJoint, conv]
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight (b - c)) _ _ ?_
  intro a
  change pU (a + b - c) * pV (c - b) * pW (c - a) =
    pU (a + (b - c)) * pW (b - (a + (b - c))) * pV (c - b)
  have h1 : a + b - c = a + (b - c) := by abel
  have h2 : c - a = b - (a + (b - c)) := by abel
  rw [h1, h2]
  ring

private lemma madimanJoint_sum_marginals {G : Type*} [AddCommGroup G] [Fintype G]
    (pU pV pW : G → ℝ) (hsumV : ∑ x : G, pV x = 1) (hsumW : ∑ x : G, pW x = 1) :
    (∑ t : G × G × G, madimanJoint pU pV pW t * Real.log (pU (t.1 + t.2.1 - t.2.2)) =
      - finEntropy pU) ∧
    (∑ t : G × G × G, madimanJoint pU pV pW t * Real.log (conv (conv pU pV) pW t.2.2) =
      - finEntropy (conv (conv pU pV) pW)) ∧
    (∑ t : G × G × G, madimanJoint pU pV pW t * Real.log (conv pU pV t.1) =
      - finEntropy (conv pU pV)) ∧
    (∑ t : G × G × G, madimanJoint pU pV pW t * Real.log (conv pU pW t.2.1) =
      - finEntropy (conv pU pW)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [finEntropy_eq_neg_sum, neg_neg]
    rw [← Fintype.sum_equiv (madimanEquiv G)
        (fun t => madimanJoint pU pV pW (madimanEquiv G t) *
          Real.log (pU ((madimanEquiv G t).1 + (madimanEquiv G t).2.1 - (madimanEquiv G t).2.2)))
        (fun t => madimanJoint pU pV pW t * Real.log (pU (t.1 + t.2.1 - t.2.2))) (fun _ => rfl)]
    have hsimp : ∀ t : G × G × G,
        madimanJoint pU pV pW (madimanEquiv G t) *
          Real.log (pU ((madimanEquiv G t).1 + (madimanEquiv G t).2.1 - (madimanEquiv G t).2.2)) =
          (pU t.1 * Real.log (pU t.1)) * pV t.2.1 * pW t.2.2 := by
      rintro ⟨u, v, w⟩
      rw [madimanJoint_equiv]
      have harg : (u + v) + (u + w) - (u + v + w) = u := by abel
      change pU u * pV v * pW w * Real.log (pU ((u + v) + (u + w) - (u + v + w))) =
        (pU u * Real.log (pU u)) * pV v * pW w
      rw [harg]; ring
    simp only [hsimp, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hsumV, hsumW, mul_one]
  · rw [finEntropy_eq_neg_sum, neg_neg]
    calc
      ∑ t : G × G × G, madimanJoint pU pV pW t * Real.log (conv (conv pU pV) pW t.2.2)
          = ∑ a : G, ∑ c : G, ∑ b : G,
              madimanJoint pU pV pW (a, b, c) * Real.log (conv (conv pU pV) pW c) := by
            simp only [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ c : G, ∑ a : G, ∑ b : G,
              madimanJoint pU pV pW (a, b, c) * Real.log (conv (conv pU pV) pW c) :=
            Finset.sum_comm
      _ = ∑ c : G, (∑ a : G, ∑ b : G, madimanJoint pU pV pW (a, b, c)) *
              Real.log (conv (conv pU pV) pW c) := by
            apply Finset.sum_congr rfl; intro c _; simp only [Finset.sum_mul]
      _ = ∑ c : G, conv (conv pU pV) pW c * Real.log (conv (conv pU pV) pW c) := by
            apply Finset.sum_congr rfl; intro c _
            congr 1
            simp only [madimanJoint_sum_b]; rfl
  · rw [finEntropy_eq_neg_sum, neg_neg]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    calc
      ∑ c : G, ∑ b : G, madimanJoint pU pV pW (a, b, c)
          = conv pU pV a * ∑ c : G, pW (c - a) := by
            simp only [madimanJoint_sum_b, ← Finset.mul_sum]
      _ = conv pU pV a := by
            rw [Fintype.sum_equiv (Equiv.subRight a) (fun c => pW (c - a)) pW (fun _ => rfl),
                hsumW, mul_one]
  · rw [finEntropy_eq_neg_sum, neg_neg]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp_rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    calc
      ∑ c : G, ∑ a : G, madimanJoint pU pV pW (a, b, c)
          = conv pU pW b * ∑ c : G, pV (c - b) := by
            simp only [madimanJoint_sum_a, ← Finset.mul_sum]
      _ = conv pU pW b := by
            rw [Fintype.sum_equiv (Equiv.subRight b) (fun c => pV (c - b)) pV (fun _ => rfl),
                hsumV, mul_one]

/-- Madiman submodularity for three independent finite distributions on a finite abelian group:
`H(U + V + W) + H(U) ≤ H(U + V) + H(U + W)`. -/
theorem finite_madiman_submodularity {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (pU pV pW : G → ℝ)
    (hpU : ∀ x, 0 ≤ pU x) (hpV : ∀ x, 0 ≤ pV x) (hpW : ∀ x, 0 ≤ pW x)
    (hsumU : ∑ x : G, pU x = 1) (hsumV : ∑ x : G, pV x = 1) (hsumW : ∑ x : G, pW x = 1) :
    finEntropy (conv (conv pU pV) pW) + finEntropy pU ≤
      finEntropy (conv pU pV) + finEntropy (conv pU pW) := by
  let P : G × G × G → ℝ := madimanJoint pU pV pW
  let Pac : G × G → ℝ := fun t => conv pU pV t.1 * pW (t.2 - t.1)
  let Pbc : G × G → ℝ := fun t => conv pU pW t.1 * pV (t.2 - t.1)
  let Pc : G → ℝ := conv (conv pU pV) pW
  let Q : G × G × G → ℝ := fun t =>
    if Pc t.2.2 = 0 then 0 else Pac (t.1, t.2.2) * Pbc (t.2.1, t.2.2) / Pc t.2.2
  have hP_nonneg : ∀ t, 0 ≤ P t := fun t => mul_nonneg (mul_nonneg (hpU _) (hpV _)) (hpW _)
  have hPac_nonneg : ∀ t, 0 ≤ Pac t := fun t => mul_nonneg (conv_nonneg hpU hpV _) (hpW _)
  have hPbc_nonneg : ∀ t, 0 ≤ Pbc t := fun t => mul_nonneg (conv_nonneg hpU hpW _) (hpV _)
  have hPc_nonneg : ∀ c, 0 ≤ Pc c := fun c => conv_nonneg (conv_nonneg hpU hpV) hpW c
  have hQ_nonneg : ∀ t, 0 ≤ Q t := by
    intro t; dsimp only [Q]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hPac_nonneg _) (hPbc_nonneg _)) (hPc_nonneg _)
  have hsum_Pac_a : ∀ c, ∑ a : G, Pac (a, c) = Pc c := fun _ => rfl
  have hsum_Pbc_b : ∀ c, ∑ b : G, Pbc (b, c) = Pc c := by
    intro c
    calc
      ∑ b : G, Pbc (b, c) = ∑ b : G, ∑ a : G, P (a, b, c) := by
        apply Finset.sum_congr rfl; intro b _; exact (madimanJoint_sum_a pU pV pW b c).symm
      _ = ∑ a : G, ∑ b : G, P (a, b, c) := Finset.sum_comm
      _ = Pc c := by simp only [P, madimanJoint_sum_b]; rfl
  have hsum_P : ∑ t : G × G × G, P t = 1 := by
    rw [← Fintype.sum_equiv (madimanEquiv G) (fun t => P (madimanEquiv G t)) P (fun _ => rfl)]
    simp only [P, madimanJoint_equiv, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hsumV, hsumW, mul_one, hsumU]
  have hsum_Q : ∑ t : G × G × G, Q t = 1 := by
    have hQ_eq : ∑ t : G × G × G, Q t = ∑ c : G, ∑ a : G, ∑ b : G, Q (a, b, c) := by
      simp only [Fintype.sum_prod_type]
      calc
        ∑ a : G, ∑ b : G, ∑ c : G, Q (a, b, c)
            = ∑ a : G, ∑ c : G, ∑ b : G, Q (a, b, c) := by
              apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ c : G, ∑ a : G, ∑ b : G, Q (a, b, c) := Finset.sum_comm
    rw [hQ_eq]
    have hinner : ∀ c : G, ∑ a : G, ∑ b : G, Q (a, b, c) = Pc c := by
      intro c; dsimp only [Q]; by_cases hc : Pc c = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        calc
          ∑ a : G, ∑ b : G, Pac (a, c) * Pbc (b, c) / Pc c
              = (∑ a : G, Pac (a, c)) * (∑ b : G, Pbc (b, c)) / Pc c := by
                simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = Pc c * Pc c / Pc c := by rw [hsum_Pac_a c, hsum_Pbc_b c]
          _ = Pc c := mul_div_cancel_right₀ (Pc c) hc
    simp only [hinner]
    exact conv_sum_one (conv_sum_one hsumU hsumV) hsumW
  have hpos_marg : ∀ a b c, 0 < P (a, b, c) →
      0 < Pac (a, c) ∧ 0 < Pbc (b, c) ∧ 0 < Pc c := by
    intro a b c hPpos
    have hPac : 0 < Pac (a, c) := by
      dsimp only [Pac]
      rw [← madimanJoint_sum_b pU pV pW a c]
      exact lt_of_lt_of_le hPpos (Finset.single_le_sum (f := fun b' => P (a, b', c))
        (fun b' _ => hP_nonneg _) (Finset.mem_univ b))
    have hPbc : 0 < Pbc (b, c) := by
      dsimp only [Pbc]
      rw [← madimanJoint_sum_a pU pV pW b c]
      exact lt_of_lt_of_le hPpos (Finset.single_le_sum (f := fun a' => P (a', b, c))
        (fun a' _ => hP_nonneg _) (Finset.mem_univ a))
    have hPc : 0 < Pc c := by
      rw [← hsum_Pac_a c]
      exact lt_of_lt_of_le hPac (Finset.single_le_sum (f := fun a' => Pac (a', c))
        (fun a' _ => hPac_nonneg _) (Finset.mem_univ a))
    exact ⟨hPac, hPbc, hPc⟩
  have hsupp : ∀ t, P t ≠ 0 → Q t ≠ 0 := by
    rintro ⟨a, b, c⟩ hPne
    obtain ⟨hPac_pos, hPbc_pos, hPc_pos⟩ :=
      hpos_marg a b c (lt_of_le_of_ne (hP_nonneg _) (Ne.symm hPne))
    dsimp only [Q]
    simp only [ne_of_gt hPc_pos, ↓reduceIte]
    exact ne_of_gt (div_pos (mul_pos hPac_pos hPbc_pos) hPc_pos)
  have hkl : 0 ≤ ∑ t : G × G × G, P t * Real.log (P t / Q t) :=
    kl_div_nonneg P Q hP_nonneg hQ_nonneg (by rw [hsum_P, hsum_Q]) hsupp
  have hpoint : ∀ t : G × G × G,
      P t * Real.log (P t / Q t) =
        P t * Real.log (pU (t.1 + t.2.1 - t.2.2)) + P t * Real.log (Pc t.2.2) -
          P t * Real.log (conv pU pV t.1) - P t * Real.log (conv pU pW t.2.1) := by
    rintro ⟨a, b, c⟩
    by_cases hP0 : P (a, b, c) = 0
    · simp [hP0]
    · have hPpos : 0 < P (a, b, c) := lt_of_le_of_ne (hP_nonneg _) (Ne.symm hP0)
      obtain ⟨hPac_pos, hPbc_pos, hPc_pos⟩ := hpos_marg a b c hPpos
      have hU_pos : 0 < pU (a + b - c) :=
        lt_of_le_of_ne (hpU _) (fun h => hP0 (by dsimp only [P, madimanJoint]; simp [← h]))
      have hV_pos : 0 < pV (c - b) :=
        lt_of_le_of_ne (hpV _) (fun h => hP0 (by dsimp only [P, madimanJoint]; simp [← h]))
      have hW_pos : 0 < pW (c - a) :=
        lt_of_le_of_ne (hpW _) (fun h => hP0 (by dsimp only [P, madimanJoint]; simp [← h]))
      have hUV_pos : 0 < conv pU pV a :=
        lt_of_le_of_ne (conv_nonneg hpU hpV a) (fun h => by
          have : Pac (a, c) = 0 := by dsimp only [Pac]; simp [← h]
          linarith)
      have hUW_pos : 0 < conv pU pW b :=
        lt_of_le_of_ne (conv_nonneg hpU hpW b) (fun h => by
          have : Pbc (b, c) = 0 := by dsimp only [Pbc]; simp [← h]
          linarith)
      have hratio : P (a, b, c) / Q (a, b, c) =
          (pU (a + b - c) * Pc c) / (conv pU pV a * conv pU pW b) := by
        dsimp only [Q, P, madimanJoint, Pac, Pbc]
        simp only [ne_of_gt hPc_pos, ↓reduceIte]
        field_simp [ne_of_gt hV_pos, ne_of_gt hW_pos, ne_of_gt hPc_pos,
          ne_of_gt hUV_pos, ne_of_gt hUW_pos]
      rw [hratio, Real.log_div (ne_of_gt (mul_pos hU_pos hPc_pos))
          (ne_of_gt (mul_pos hUV_pos hUW_pos)),
        Real.log_mul (ne_of_gt hU_pos) (ne_of_gt hPc_pos),
        Real.log_mul (ne_of_gt hUV_pos) (ne_of_gt hUW_pos)]
      ring
  obtain ⟨htermU, htermPc, htermUV, htermUW⟩ := madimanJoint_sum_marginals pU pV pW hsumV hsumW
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hkl
  rw [htermU, htermPc, htermUV, htermUW] at hkl
  linarith

private lemma card_toFinset_subgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) :
    (H : Set G).toFinset.card = Fintype.card H := by
  rw [Set.toFinset_card]
  exact Fintype.card_congr (Equiv.refl _)

private noncomputable def unifFinset {G : Type*} [DecidableEq G] (S : Finset G) : G → ℝ :=
  fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0

private noncomputable def unifDist {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) : G → ℝ :=
  fun x => if x ∈ H then (Fintype.card H : ℝ)⁻¹ else 0

private lemma unifFinset_nonneg {G : Type*} [DecidableEq G] (S : Finset G) (x : G) :
    0 ≤ unifFinset S x := by
  dsimp only [unifFinset]
  split_ifs
  · positivity
  · exact le_rfl

private lemma unifFinset_sum {G : Type*} [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : S.Nonempty) :
    ∑ x : G, unifFinset S x = 1 := by
  dsimp only [unifFinset]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  have hne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  exact mul_inv_cancel₀ hne

private lemma unifDist_eq_unifFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) :
    unifDist H = unifFinset (H : Set G).toFinset := by
  funext x
  simp only [unifDist, unifFinset, Set.mem_toFinset, SetLike.mem_coe, card_toFinset_subgroup]

private lemma unifDist_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) (x : G) :
    0 ≤ unifDist H x := by
  rw [unifDist_eq_unifFinset]
  exact unifFinset_nonneg _ x

private lemma unifDist_sum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) :
    ∑ x : G, unifDist H x = 1 := by
  rw [unifDist_eq_unifFinset]
  apply unifFinset_sum
  exact ⟨0, Set.mem_toFinset.mpr H.zero_mem⟩

private lemma finEntropy_unifFinset {G : Type*} [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) :
    finEntropy (unifFinset S) = Real.log (S.card : ℝ) := by
  rw [finEntropy_eq_neg_sum]
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  calc
    - ∑ x : G, unifFinset S x * Real.log (unifFinset S x)
        = - ∑ x ∈ S, (S.card : ℝ)⁻¹ * Real.log ((S.card : ℝ)⁻¹) := by
          congr 1
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · apply Finset.sum_congr rfl
            intro x hx; simp [unifFinset, hx]
          · intro x _ hx; simp [unifFinset, hx]
    _ = - ((S.card : ℝ) * ((S.card : ℝ)⁻¹ * (- Real.log (S.card : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Real.log_inv]
    _ = Real.log (S.card : ℝ) := by
          field_simp [ne_of_gt hpos]

private lemma finEntropy_unifDist {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) :
    finEntropy (unifDist H) = Real.log (Fintype.card H : ℝ) := by
  rw [unifDist_eq_unifFinset, finEntropy_unifFinset ⟨0, Set.mem_toFinset.mpr H.zero_mem⟩,
      card_toFinset_subgroup]

private lemma finEntropy_le_log_card_support {G : Type*} [Fintype G] [DecidableEq G]
    {p : G → ℝ} {S : Finset G} (hS : S.Nonempty)
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : G, p x = 1)
    (hsupp : ∀ x, p x ≠ 0 → x ∈ S) :
    finEntropy p ≤ Real.log (S.card : ℝ) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hkl := kl_div_nonneg p (unifFinset S) hp (unifFinset_nonneg S)
    (by rw [hsum, unifFinset_sum hS]) (by
      intro x hx
      simp only [unifFinset, hsupp x hx, ↓reduceIte]
      exact inv_ne_zero (ne_of_gt hpos))
  have hrew : ∑ x : G, p x * Real.log (p x / unifFinset S x) =
      - finEntropy p + Real.log (S.card : ℝ) := by
    rw [finEntropy_eq_neg_sum, neg_neg]
    calc
      ∑ x : G, p x * Real.log (p x / unifFinset S x)
          = ∑ x : G, (p x * Real.log (p x) + p x * Real.log (S.card : ℝ)) := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hpx : p x = 0
            · simp [hpx]
            · have hxS : x ∈ S := hsupp x hpx
              simp only [unifFinset, hxS, ↓reduceIte, div_inv_eq_mul]
              rw [Real.log_mul hpx (ne_of_gt hpos)]
              ring
      _ = (∑ x : G, p x * Real.log (p x)) + (∑ x : G, p x) * Real.log (S.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = (∑ x : G, p x * Real.log (p x)) + Real.log (S.card : ℝ) := by
            rw [hsum, one_mul]
  linarith

private lemma finEntropy_le_finEntropy_conv {G : Type*} [AddCommGroup G] [Fintype G]
    (p q : G → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsum_p : ∑ x : G, p x = 1) (hsum_q : ∑ x : G, q x = 1) :
    finEntropy q ≤ finEntropy (conv p q) := by
  let P : G × G → ℝ := fun t => p t.1 * q (t.2 - t.1)
  let Q : G × G → ℝ := fun t => p t.1 * conv p q t.2
  have hP_nonneg : ∀ t, 0 ≤ P t := fun t => mul_nonneg (hp t.1) (hq _)
  have hQ_nonneg : ∀ t, 0 ≤ Q t := fun t => mul_nonneg (hp t.1) (conv_nonneg hp hq t.2)
  have hsum_P : ∑ t : G × G, P t = 1 := by
    simp only [P, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact conv_sum_one hsum_p hsum_q
  have hsum_Q : ∑ t : G × G, Q t = 1 := by
    simp only [Q, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum_p, conv_sum_one hsum_p hsum_q, mul_one]
  have hsupp : ∀ t, P t ≠ 0 → Q t ≠ 0 := by
    rintro ⟨x, z⟩ hne
    have hpos : 0 < p x * q (z - x) := lt_of_le_of_ne (hP_nonneg (x, z)) (Ne.symm hne)
    have hpx : 0 < p x := by
      by_contra h
      have h0 : p x = 0 := le_antisymm (not_lt.mp h) (hp x)
      simp [h0] at hpos
    have hconv_pos : 0 < conv p q z :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun x' => p x' * q (z - x'))
        (fun x' _ => mul_nonneg (hp x') (hq _)) (Finset.mem_univ x))
    exact ne_of_gt (mul_pos hpx hconv_pos)
  have hkl := kl_div_nonneg P Q hP_nonneg hQ_nonneg (by rw [hsum_P, hsum_Q]) hsupp
  have hpoint : ∀ t : G × G,
      P t * Real.log (P t / Q t) = P t * Real.log (q (t.2 - t.1)) - P t * Real.log (conv p q t.2) := by
    rintro ⟨x, z⟩
    by_cases hP0 : P (x, z) = 0
    · simp [hP0]
    · have hpos : 0 < p x * q (z - x) := lt_of_le_of_ne (hP_nonneg (x, z)) (Ne.symm hP0)
      have hpx_ne : p x ≠ 0 := fun h => by simp [P, h] at hP0
      have hq_ne : q (z - x) ≠ 0 := fun h => by simp [P, h] at hP0
      have hconv_pos : 0 < conv p q z :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun x' => p x' * q (z - x'))
          (fun x' _ => mul_nonneg (hp x') (hq _)) (Finset.mem_univ x))
      have hdiv : P (x, z) / Q (x, z) = q (z - x) / conv p q z := by
        dsimp only [P, Q]
        exact mul_div_mul_left _ _ hpx_ne
      rw [hdiv, Real.log_div hq_ne (ne_of_gt hconv_pos)]
      ring
  have h1 : ∑ t : G × G, P t * Real.log (q (t.2 - t.1)) = - finEntropy q := by
    rw [finEntropy_eq_neg_sum, neg_neg]
    simp only [P, Fintype.sum_prod_type]
    calc
      ∑ x : G, ∑ z : G, p x * q (z - x) * Real.log (q (z - x))
          = ∑ x : G, p x * ∑ z : G, q (z - x) * Real.log (q (z - x)) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro z _; ring
      _ = ∑ x : G, p x * ∑ y : G, q y * Real.log (q y) := by
            apply Finset.sum_congr rfl; intro x _
            congr 1
            exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
      _ = ∑ y : G, q y * Real.log (q y) := by
            rw [← Finset.sum_mul, hsum_p, one_mul]
  have h2 : ∑ t : G × G, P t * Real.log (conv p q t.2) = - finEntropy (conv p q) := by
    rw [finEntropy_eq_neg_sum, neg_neg]
    simp only [P, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_mul]
    rfl
  simp_rw [hpoint, Finset.sum_sub_distrib] at hkl
  rw [h1, h2] at hkl
  linarith

private theorem subgroup_unif_conv_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H K : AddSubgroup G) :
    conv (unifDist H) (unifDist K) = unifDist (H ⊔ K) := by
  have hzero : ∀ z : G, z ∉ H ⊔ K → conv (unifDist H) (unifDist K) z = 0 := by
    intro z hz
    dsimp only [conv, unifDist]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxH : x ∈ H
    · by_cases hzxK : z - x ∈ K
      · exfalso
        apply hz
        have : z = x + (z - x) := by abel
        rw [this]
        exact (H ⊔ K).add_mem (le_sup_left (a := H) (b := K) hxH)
          (le_sup_right (a := H) (b := K) hzxK)
      · simp [hzxK]
    · simp [hxH]
  have hconst : ∀ z : G, z ∈ H ⊔ K →
      conv (unifDist H) (unifDist K) z = conv (unifDist H) (unifDist K) 0 := by
    intro z hz
    rw [AddSubgroup.mem_sup] at hz
    rcases hz with ⟨h, hh, k, hk, rfl⟩
    dsimp only [conv, unifDist]
    refine Fintype.sum_equiv (Equiv.subRight h) _ _ ?_
    intro x
    have hmemH : x ∈ H ↔ x - h ∈ H :=
      ⟨fun hx => H.sub_mem hx hh, fun hx => by simpa using H.add_mem hx hh⟩
    have hmemK : h + k - x ∈ K ↔ 0 - (x - h) ∈ K := by
      have heq : h + k - x = k + (0 - (x - h)) := by abel
      rw [heq]
      exact ⟨fun h1 => by simpa using K.sub_mem h1 hk, fun h1 => K.add_mem hk h1⟩
    change (if x ∈ H then (Fintype.card H : ℝ)⁻¹ else 0) *
        (if h + k - x ∈ K then (Fintype.card K : ℝ)⁻¹ else 0) =
      (if x - h ∈ H then (Fintype.card H : ℝ)⁻¹ else 0) *
        (if 0 - (x - h) ∈ K then (Fintype.card K : ℝ)⁻¹ else 0)
    simp only [hmemH, hmemK]
  have hval : conv (unifDist H) (unifDist K) 0 = (Fintype.card (↥(H ⊔ K)) : ℝ)⁻¹ := by
    have hsum1 : ∑ z : G, conv (unifDist H) (unifDist K) z = 1 :=
      conv_sum_one (unifDist_sum H) (unifDist_sum K)
    have hsum2 : ∑ z : G, conv (unifDist H) (unifDist K) z =
        (Fintype.card (↥(H ⊔ K)) : ℝ) * conv (unifDist H) (unifDist K) 0 := by
      calc
        ∑ z : G, conv (unifDist H) (unifDist K) z
            = ∑ z ∈ ((H ⊔ K : AddSubgroup G) : Set G).toFinset,
                conv (unifDist H) (unifDist K) z := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro z _ hz
              exact hzero z (by simpa [Set.mem_toFinset] using hz)
        _ = ∑ _z ∈ ((H ⊔ K : AddSubgroup G) : Set G).toFinset,
                conv (unifDist H) (unifDist K) 0 := by
              apply Finset.sum_congr rfl
              intro z hz
              exact hconst z (by simpa [Set.mem_toFinset] using hz)
        _ = (Fintype.card (↥(H ⊔ K)) : ℝ) * conv (unifDist H) (unifDist K) 0 := by
              rw [Finset.sum_const, nsmul_eq_mul, card_toFinset_subgroup]
    rw [hsum2] at hsum1
    exact eq_inv_of_mul_eq_one_right hsum1
  funext z
  by_cases hz : z ∈ H ⊔ K
  · rw [hconst z hz, hval]
    simp [unifDist, hz]
  · rw [hzero z hz]
    simp [unifDist, hz]

private lemma card_bot_addSubgroup {G : Type*} [AddCommGroup G]
    [Fintype (↥(⊥ : AddSubgroup G))] :
    Fintype.card (↥(⊥ : AddSubgroup G)) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨0, AddSubgroup.zero_mem _⟩, fun ⟨x, hx⟩ => by
    ext; exact AddSubgroup.mem_bot.mp hx⟩

private lemma conv_unifDist_bot {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (p : G → ℝ) :
    conv p (unifDist (⊥ : AddSubgroup G)) = p := by
  funext z
  dsimp only [conv, unifDist]
  rw [Finset.sum_eq_single z]
  · have hsub : z - z ∈ (⊥ : AddSubgroup G) := by simp
    simp only [hsub, ↓reduceIte, card_bot_addSubgroup, Nat.cast_one, inv_one, mul_one]
  · intro x _ hxz
    have : z - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
    simp [AddSubgroup.mem_bot, this]
  · intro hz; exact (hz (Finset.mem_univ z)).elim

private lemma finEntropy_conv_iSup_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : G, p x = 1) :
    ∀ {t : ℕ} (K : Fin t → AddSubgroup G),
      finEntropy (conv p (unifDist (⨆ r : Fin t, K r))) ≤
        finEntropy p + ∑ r : Fin t, (finEntropy (conv p (unifDist (K r))) - finEntropy p)
  | 0, K => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, iSup_of_empty,
      conv_unifDist_bot]
    exact le_rfl
  | t + 1, K => by
    have hiSup : (⨆ r : Fin (t + 1), K r) =
        (⨆ r : Fin t, K r.castSucc) ⊔ K (Fin.last t) := by
      apply le_antisymm
      · refine iSup_le fun r => ?_
        refine Fin.lastCases ?_ (fun i => ?_) r
        · exact le_sup_right
        · exact le_trans (le_iSup (fun j : Fin t => K j.castSucc) i) le_sup_left
      · refine sup_le ?_ (le_iSup K (Fin.last t))
        exact iSup_le (fun i => le_iSup K i.castSucc)
    rw [hiSup, ← subgroup_unif_conv_eq, ← conv_assoc]
    have hmad := finite_madiman_submodularity p
      (unifDist (⨆ r : Fin t, K r.castSucc)) (unifDist (K (Fin.last t)))
      hp (unifDist_nonneg _) (unifDist_nonneg _)
      hsum (unifDist_sum _) (unifDist_sum _)
    have hih := finEntropy_conv_iSup_le p hp hsum (fun r : Fin t => K r.castSucc)
    rw [Fin.sum_univ_castSucc]
    linarith

/-- Core Madiman subgroup-sum cardinality bound:
`|⨆ r, K r| ≤ |S| * ∏ r, (|S + K r| / |S|)`. -/
theorem madiman_subgroup_sum_card_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) {t : ℕ} (K : Fin t → AddSubgroup G) :
    (Fintype.card (↥(⨆ r : Fin t, K r : AddSubgroup G)) : ℝ) ≤
      (S.card : ℝ) * ∏ r : Fin t, (((S + (K r : Set G).toFinset).card : ℝ) / (S.card : ℝ)) := by
  let Ht : AddSubgroup G := ⨆ r : Fin t, K r
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hHt_pos : (0 : ℝ) < (Fintype.card Ht : ℝ) := by
    have : Nonempty Ht := ⟨⟨0, Ht.zero_mem⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hSK_nonempty : ∀ r : Fin t, (S + (K r : Set G).toFinset).Nonempty := by
    intro r
    rcases hS with ⟨s, hs⟩
    exact ⟨s + 0, Finset.add_mem_add hs (Set.mem_toFinset.mpr (K r).zero_mem)⟩
  have hSK_pos : ∀ r : Fin t, (0 : ℝ) < ((S + (K r : Set G).toFinset).card : ℝ) :=
    fun r => Nat.cast_pos.mpr (Finset.card_pos.mpr (hSK_nonempty r))
  have hlog_Ht_le : Real.log (Fintype.card Ht : ℝ) ≤
      finEntropy (conv (unifFinset S) (unifDist Ht)) := by
    rw [← finEntropy_unifDist Ht]
    exact finEntropy_le_finEntropy_conv (unifFinset S) (unifDist Ht)
      (unifFinset_nonneg S) (unifDist_nonneg Ht) (unifFinset_sum hS) (unifDist_sum Ht)
  have hsub := finEntropy_conv_iSup_le (unifFinset S) (unifFinset_nonneg S) (unifFinset_sum hS) K
  have hterm : ∀ r : Fin t,
      finEntropy (conv (unifFinset S) (unifDist (K r))) - finEntropy (unifFinset S) ≤
        Real.log (((S + (K r : Set G).toFinset).card : ℝ) / (S.card : ℝ)) := by
    intro r
    rw [finEntropy_unifFinset hS, Real.log_div (ne_of_gt (hSK_pos r)) (ne_of_gt hS_pos)]
    have hsupp : ∀ z : G, conv (unifFinset S) (unifDist (K r)) z ≠ 0 →
        z ∈ S + (K r : Set G).toFinset := by
      intro z hz
      have hex : ∃ x : G, unifFinset S x * unifDist (K r) (z - x) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hz
        exact Finset.sum_eq_zero (fun x _ => hall x)
      rcases hex with ⟨x, hx⟩
      have hxS : x ∈ S := by
        by_contra hnot
        apply hx; simp [unifFinset, hnot]
      have hzxK : z - x ∈ K r := by
        by_contra hnot
        apply hx; simp [unifDist, hnot]
      have heq : z = x + (z - x) := by abel
      rw [heq]
      exact Finset.add_mem_add hxS (Set.mem_toFinset.mpr hzxK)
    have hle := finEntropy_le_log_card_support (hSK_nonempty r)
      (conv_nonneg (unifFinset_nonneg S) (unifDist_nonneg (K r)))
      (conv_sum_one (unifFinset_sum hS) (unifDist_sum (K r))) hsupp
    linarith
  have hlog_le : Real.log (Fintype.card Ht : ℝ) ≤
      Real.log ((S.card : ℝ) *
        ∏ r : Fin t, (((S + (K r : Set G).toFinset).card : ℝ) / (S.card : ℝ))) := by
    have hprod_pos : 0 < ∏ r : Fin t, (((S + (K r : Set G).toFinset).card : ℝ) / (S.card : ℝ)) :=
      Finset.prod_pos (fun r _ => div_pos (hSK_pos r) hS_pos)
    rw [Real.log_mul (ne_of_gt hS_pos) (ne_of_gt hprod_pos),
        Real.log_prod (fun r _ => ne_of_gt (div_pos (hSK_pos r) hS_pos))]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hterm r)
    rw [finEntropy_unifFinset hS] at hsub hsum_le
    linarith
  have hrhs_pos : 0 < (S.card : ℝ) *
      ∏ r : Fin t, (((S + (K r : Set G).toFinset).card : ℝ) / (S.card : ℝ)) :=
    mul_pos hS_pos (Finset.prod_pos (fun r _ => div_pos (hSK_pos r) hS_pos))
  rwa [Real.log_le_log_iff hHt_pos hrhs_pos] at hlog_le

end FiniteEntropy

section WeightedGreedy

/-- Weighted Cauchy-Schwarz intersection step. -/
theorem weighted_cauchy_schwarz_intersection_step
    {G ι : Type*} [DecidableEq G] [DecidableEq ι]
    (C_bad : Finset ι) (ν : ι → ℝ)
    (hν_nonneg : ∀ c ∈ C_bad, 0 ≤ ν c)
    (hν_pos : 0 < ∑ c ∈ C_bad, ν c)
    (S : Finset G) (hS : S.Nonempty)
    (A' : ι → Finset G) (γ : ℝ) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (h_dense : ∀ c ∈ C_bad, γ * (S.card : ℝ) ≤ ((S ∩ A' c).card : ℝ)) :
    ∃ c_star ∈ C_bad,
      let S_next := S ∩ A' c_star
      let C_next := C_bad.filter (fun c =>
        (γ ^ 2 / 2) * (S_next.card : ℝ) ≤ ((S_next ∩ A' c).card : ℝ))
      S_next.Nonempty ∧
        γ ^ 2 * (S.card : ℝ) ≤ (S_next.card : ℝ) ∧
        (γ ^ 2 / 2) * (∑ c ∈ C_bad, ν c) ≤ ∑ c ∈ C_next, ν c := by
  let W : ℝ := ∑ c ∈ C_bad, ν c
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  let f : G → ℝ := fun x => ∑ c ∈ C_bad, if x ∈ A' c then ν c else 0
  have hsum_f : ∑ x ∈ S, f x = ∑ c ∈ C_bad, ν c * ((S ∩ A' c).card : ℝ) := by
    simp only [f]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_f_ge : γ * (S.card : ℝ) * W ≤ ∑ x ∈ S, f x := by
    rw [hsum_f]
    calc
      γ * (S.card : ℝ) * W = ∑ c ∈ C_bad, ν c * (γ * (S.card : ℝ)) := by
        dsimp only [W]; rw [← Finset.sum_mul, mul_comm]
      _ ≤ ∑ c ∈ C_bad, ν c * ((S ∩ A' c).card : ℝ) :=
        Finset.sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (h_dense c hc) (hν_nonneg c hc))
  have hsum_f_sq : ∑ x ∈ S, (f x) ^ 2 =
      ∑ c₁ ∈ C_bad, ν c₁ * (∑ c₂ ∈ C_bad, ν c₂ * (((S ∩ A' c₁) ∩ A' c₂).card : ℝ)) := by
    have hsq : ∀ x ∈ S, (f x) ^ 2 =
        ∑ c₁ ∈ C_bad, ∑ c₂ ∈ C_bad,
          (if x ∈ A' c₁ then ν c₁ else 0) * (if x ∈ A' c₂ then ν c₂ else 0) := by
      intro x _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c₁ _; rw [Finset.mul_sum]
    calc
      ∑ x ∈ S, (f x) ^ 2
          = ∑ x ∈ S, ∑ c₁ ∈ C_bad, ∑ c₂ ∈ C_bad,
              (if x ∈ A' c₁ then ν c₁ else 0) * (if x ∈ A' c₂ then ν c₂ else 0) :=
            Finset.sum_congr rfl hsq
      _ = ∑ c₁ ∈ C_bad, ∑ x ∈ S, ∑ c₂ ∈ C_bad,
              (if x ∈ A' c₁ then ν c₁ else 0) * (if x ∈ A' c₂ then ν c₂ else 0) :=
            Finset.sum_comm
      _ = ∑ c₁ ∈ C_bad, ∑ c₂ ∈ C_bad, ∑ x ∈ S,
              (if x ∈ A' c₁ then ν c₁ else 0) * (if x ∈ A' c₂ then ν c₂ else 0) := by
            apply Finset.sum_congr rfl; intro c₁ _; exact Finset.sum_comm
      _ = ∑ c₁ ∈ C_bad, ν c₁ * (∑ c₂ ∈ C_bad, ν c₂ * (((S ∩ A' c₁) ∩ A' c₂).card : ℝ)) := by
            apply Finset.sum_congr rfl; intro c₁ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro c₂ _
            have hterm : ∑ x ∈ S, (if x ∈ A' c₁ then ν c₁ else 0) * (if x ∈ A' c₂ then ν c₂ else 0) =
                ∑ x ∈ S, if x ∈ A' c₁ ∧ x ∈ A' c₂ then ν c₁ * ν c₂ else 0 := by
              apply Finset.sum_congr rfl; intro x _
              by_cases h1 : x ∈ A' c₁ <;> by_cases h2 : x ∈ A' c₂ <;> simp [h1, h2]
            rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hfilt : S.filter (fun x => x ∈ A' c₁ ∧ x ∈ A' c₂) = (S ∩ A' c₁) ∩ A' c₂ := by
              ext x; simp [Finset.mem_filter, Finset.mem_inter]
            rw [hfilt]; ring
  have hcs : (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
    have hnonneg : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    have hexpand : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
        2 * ((S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 - (∑ x ∈ S, f x) ^ 2) := by
      have h1 : ∀ x y : G, (f x - f y) ^ 2 = (f x) ^ 2 + (f y) ^ 2 - 2 * (f x * f y) :=
        fun x y => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hsq_ge : (γ * (S.card : ℝ) * W) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
    have hlhs_nonneg : 0 ≤ γ * (S.card : ℝ) * W := by positivity
    exact le_trans (pow_le_pow_left₀ hlhs_nonneg hsum_f_ge 2) hcs
  have hD_ge : γ ^ 2 * (S.card : ℝ) * W ^ 2 ≤
      ∑ c₁ ∈ C_bad, ν c₁ * (∑ c₂ ∈ C_bad, ν c₂ * (((S ∩ A' c₁) ∩ A' c₂).card : ℝ)) := by
    rw [← hsum_f_sq]
    have : (S.card : ℝ) * (γ ^ 2 * (S.card : ℝ) * W ^ 2) ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
      have heq : (S.card : ℝ) * (γ ^ 2 * (S.card : ℝ) * W ^ 2) = (γ * (S.card : ℝ) * W) ^ 2 := by ring
      rw [heq]; exact hsq_ge
    exact le_of_mul_le_mul_left this hS_pos
  have hex_pos : ∃ c₀ ∈ C_bad, 0 < ν c₀ := by
    by_contra h
    push Not at h
    have hle : ∑ c ∈ C_bad, ν c ≤ 0 := Finset.sum_nonpos h
    linarith
  have hex_star : ∃ c_star ∈ C_bad,
      γ ^ 2 * (S.card : ℝ) * W ≤ ∑ c₂ ∈ C_bad, ν c₂ * (((S ∩ A' c_star) ∩ A' c₂).card : ℝ) := by
    by_contra hall
    push Not at hall
    rcases hex_pos with ⟨c₀, hc₀, hνc₀⟩
    have hlt : ∑ c₁ ∈ C_bad, ν c₁ * (∑ c₂ ∈ C_bad, ν c₂ * (((S ∩ A' c₁) ∩ A' c₂).card : ℝ)) <
        ∑ c₁ ∈ C_bad, ν c₁ * (γ ^ 2 * (S.card : ℝ) * W) :=
      Finset.sum_lt_sum
        (fun c hc => mul_le_mul_of_nonneg_left (le_of_lt (hall c hc)) (hν_nonneg c hc))
        ⟨c₀, hc₀, mul_lt_mul_of_pos_left (hall c₀ hc₀) hνc₀⟩
    have hrhs : ∑ c₁ ∈ C_bad, ν c₁ * (γ ^ 2 * (S.card : ℝ) * W) = γ ^ 2 * (S.card : ℝ) * W ^ 2 := by
      rw [← Finset.sum_mul]; dsimp only [W]; ring
    linarith
  rcases hex_star with ⟨c_star, hc_star, hstar_ge⟩
  refine ⟨c_star, hc_star, ?_, ?_, ?_⟩
  · have hcard_pos : (0 : ℝ) < ((S ∩ A' c_star).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hγ_pos hS_pos) (h_dense c_star hc_star)
    exact Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  · have hγsq : γ ^ 2 ≤ γ := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right hγsq (le_of_lt hS_pos)) (h_dense c_star hc_star)
  · let S_next := S ∩ A' c_star
    let C_next := C_bad.filter (fun c =>
      (γ ^ 2 / 2) * (S_next.card : ℝ) ≤ ((S_next ∩ A' c).card : ℝ))
    let C_rem := C_bad.filter (fun c =>
      ¬ ((γ ^ 2 / 2) * (S_next.card : ℝ) ≤ ((S_next ∩ A' c).card : ℝ)))
    have hS_next_le : (S_next.card : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    have hsplit : ∑ c₂ ∈ C_bad, ν c₂ * ((S_next ∩ A' c₂).card : ℝ) =
        (∑ c₂ ∈ C_next, ν c₂ * ((S_next ∩ A' c₂).card : ℝ)) +
        (∑ c₂ ∈ C_rem, ν c₂ * ((S_next ∩ A' c₂).card : ℝ)) := by
      exact (Finset.sum_filter_add_sum_filter_not C_bad _ _).symm
    have hpart1 : ∑ c₂ ∈ C_next, ν c₂ * ((S_next ∩ A' c₂).card : ℝ) ≤
        (∑ c₂ ∈ C_next, ν c₂) * (S.card : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun c hc => ?_
      have hc_bad : c ∈ C_bad := (Finset.mem_filter.mp hc).1
      have hcard_le : ((S_next ∩ A' c).card : ℝ) ≤ (S.card : ℝ) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hS_next_le
      exact mul_le_mul_of_nonneg_left hcard_le (hν_nonneg c hc_bad)
    have hpart2 : ∑ c₂ ∈ C_rem, ν c₂ * ((S_next ∩ A' c₂).card : ℝ) ≤
        W * ((γ ^ 2 / 2) * (S.card : ℝ)) := by
      have h1 : ∑ c₂ ∈ C_rem, ν c₂ * ((S_next ∩ A' c₂).card : ℝ) ≤
          ∑ c₂ ∈ C_rem, ν c₂ * ((γ ^ 2 / 2) * (S.card : ℝ)) := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hmem := Finset.mem_filter.mp hc
        have hlt : ((S_next ∩ A' c).card : ℝ) < (γ ^ 2 / 2) * (S_next.card : ℝ) :=
          not_le.mp hmem.2
        have hle : ((S_next ∩ A' c).card : ℝ) ≤ (γ ^ 2 / 2) * (S.card : ℝ) :=
          le_trans (le_of_lt hlt) (mul_le_mul_of_nonneg_left hS_next_le (by positivity))
        exact mul_le_mul_of_nonneg_left hle (hν_nonneg c hmem.1)
      have hrem_le_W : ∑ c₂ ∈ C_rem, ν c₂ ≤ W := by
        dsimp only [W, C_rem]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun c hc _ => hν_nonneg c hc)
      rw [← Finset.sum_mul] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right hrem_le_W (by positivity))
    have hcomb : (γ ^ 2 / 2) * W * (S.card : ℝ) ≤ (∑ c₂ ∈ C_next, ν c₂) * (S.card : ℝ) := by
      change γ ^ 2 * (S.card : ℝ) * W ≤ ∑ c₂ ∈ C_bad, ν c₂ * ((S_next ∩ A' c₂).card : ℝ) at hstar_ge
      linarith
    exact le_of_mul_le_mul_right hcomb hS_pos

private noncomputable def gammaSeq (δ₁ : ℝ) (r : ℕ) : ℝ :=
  2 * (δ₁ / 2) ^ (2 ^ r)

private noncomputable def rhoSeq (δ₁ : ℝ) (r : ℕ) : ℝ :=
  (δ₁ / 2) ^ (2 ^ (r + 1) - 2)

private lemma gammaSeq_zero (δ₁ : ℝ) : gammaSeq δ₁ 0 = δ₁ := by
  simp only [gammaSeq, pow_zero, pow_one]; ring

private lemma gammaSeq_succ (δ₁ : ℝ) (r : ℕ) :
    gammaSeq δ₁ (r + 1) = (gammaSeq δ₁ r) ^ 2 / 2 := by
  simp only [gammaSeq, pow_succ]
  rw [mul_pow, ← pow_mul]; ring

private lemma gammaSeq_pos {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (r : ℕ) : 0 < gammaSeq δ₁ r := by
  dsimp only [gammaSeq]; positivity

private lemma gammaSeq_le_one {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (r : ℕ) :
    gammaSeq δ₁ r ≤ 1 := by
  dsimp only [gammaSeq]
  have hbase_nonneg : 0 ≤ δ₁ / 2 := by linarith
  have hpow_ge : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hpow_le : (δ₁ / 2) ^ (2 ^ r) ≤ (δ₁ / 2) ^ 1 :=
    pow_le_pow_of_le_one hbase_nonneg (by linarith) hpow_ge
  rw [pow_one] at hpow_le
  linarith

private lemma rhoSeq_zero (δ₁ : ℝ) : rhoSeq δ₁ 0 = 1 := by
  simp [rhoSeq]

private lemma rhoSeq_pos {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (r : ℕ) : 0 < rhoSeq δ₁ r := by
  dsimp only [rhoSeq]; positivity

private lemma rhoSeq_le_one {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (r : ℕ) :
    rhoSeq δ₁ r ≤ 1 := by
  dsimp only [rhoSeq]
  exact pow_le_one₀ (by linarith) (by linarith)

private lemma rhoSeq_antitone {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    rhoSeq δ₁ r₂ ≤ rhoSeq δ₁ r₁ := by
  dsimp only [rhoSeq]
  have hexp : 2 ^ (r₁ + 1) - 2 ≤ 2 ^ (r₂ + 1) - 2 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right h 1)) 2
  exact pow_le_pow_of_le_one (by linarith) (by linarith) hexp

private lemma rhoSeq_succ (δ₁ : ℝ) (r : ℕ) :
    rhoSeq δ₁ (r + 1) = ((gammaSeq δ₁ r) ^ 2 / 2) * (1 / 2) * rhoSeq δ₁ r := by
  have hge : 2 ≤ 2 ^ (r + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hexp : 2 ^ (r + 1) + (2 ^ (r + 1) - 2) = 2 ^ (r + 2) - 2 := by
    have hpow : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by
      rw [pow_succ]; ring
    omega
  rw [← gammaSeq_succ]
  dsimp only [rhoSeq, gammaSeq]
  have hrhs : 2 * (δ₁ / 2) ^ (2 ^ (r + 1)) * (1 / 2) * (δ₁ / 2) ^ (2 ^ (r + 1) - 2) =
      (δ₁ / 2) ^ (2 ^ (r + 1)) * (δ₁ / 2) ^ (2 ^ (r + 1) - 2) := by ring
  rw [hrhs, ← pow_add, hexp]

private lemma rhoSeq_succ_le_gamma_sq (δ₁ : ℝ) (hδ₁ : 0 < δ₁) (r : ℕ) :
    rhoSeq δ₁ (r + 1) ≤ (gammaSeq δ₁ r) ^ 2 * rhoSeq δ₁ r := by
  rw [rhoSeq_succ]
  have hnonneg : 0 ≤ (gammaSeq δ₁ r) ^ 2 * rhoSeq δ₁ r :=
    mul_nonneg (sq_nonneg _) (le_of_lt (rhoSeq_pos hδ₁ r))
  linarith

private lemma iSup_fin_snoc {G ι : Type*} [AddCommGroup G]
    (K : ι → AddSubgroup G) {r : ℕ} (cs : Fin r → ι) (c_star : ι) :
    (⨆ j : Fin (r + 1), K (Fin.snoc (α := fun _ => ι) cs c_star j)) =
      (⨆ j : Fin r, K (cs j)) ⊔ K c_star := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]; exact le_sup_right
    · simp only [Fin.snoc_castSucc]
      exact le_trans (le_iSup (fun i' : Fin r => K (cs i')) i) le_sup_left
  · refine sup_le ?_ ?_
    · refine iSup_le fun i => ?_
      have h := le_iSup (fun j : Fin (r + 1) => K (Fin.snoc (α := fun _ => ι) cs c_star j)) i.castSucc
      simpa only [Fin.snoc_castSucc] using h
    · have h := le_iSup (fun j : Fin (r + 1) => K (Fin.snoc (α := fun _ => ι) cs c_star j)) (Fin.last r)
      simpa only [Fin.snoc_last] using h

private lemma greedy_budget_contradiction
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hMG : 2 ≤ Fintype.card G) {τ : ℝ} (hτ_pos : 0 < τ) (H : AddSubgroup G)
    (hH_grow : ((Fintype.card G : ℝ) ^ τ) ^ (Nat.floor (1 / τ) + 1) ≤ (Fintype.card H : ℝ)) :
    False := by
  let T : ℕ := Nat.floor (1 / τ)
  have hMG_gt_one : (1 : ℝ) < (Fintype.card G : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_le.mpr hMG
    linarith
  have hMG_nonneg : (0 : ℝ) ≤ (Fintype.card G : ℝ) := by linarith
  have hexp_gt_one : (1 : ℝ) < ((T + 1 : ℕ) : ℝ) * τ := by
    have hfl : 1 / τ < (T : ℝ) + 1 := Nat.lt_floor_add_one (1 / τ)
    have hmul : (1 / τ) * τ < ((T : ℝ) + 1) * τ := mul_lt_mul_of_pos_right hfl hτ_pos
    rw [one_div_mul_cancel (ne_of_gt hτ_pos)] at hmul
    simpa only [Nat.cast_add, Nat.cast_one] using hmul
  have hpow_gt : (Fintype.card G : ℝ) < ((Fintype.card G : ℝ) ^ τ) ^ (T + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMG_nonneg]
    calc
      (Fintype.card G : ℝ) = (Fintype.card G : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (Fintype.card G : ℝ) ^ (τ * ((T + 1 : ℕ) : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hMG_gt_one (by linarith)
  have hH_le_G : (Fintype.card H : ℝ) ≤ (Fintype.card G : ℝ) :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  linarith

private lemma greedy_stop_card_bound
    {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A₀ S : Finset G) (hA₀ : A₀.Nonempty) (hS : S.Nonempty) (hS_sub : S ⊆ A₀)
    (C'' : Finset ι) (K : ι → AddSubgroup G) (A' : ι → Finset G)
    (hA'_sub : ∀ c ∈ C'', A' c ⊆ A₀)
    (δ₁ M₁ : ℝ) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (hM₁ : 1 ≤ M₁)
    (hA'_sum : ∀ c ∈ C'', ((A' c + (K c : Set G).toFinset).card : ℝ) ≤ M₁ * ((A' c).card : ℝ))
    {T r : ℕ} (hr_le_T : r ≤ T) (cs : Fin r → ι) (hcs : ∀ j, cs j ∈ C'')
    (hS_A' : ∀ j : Fin r, S ⊆ A' (cs j))
    (hS_card : rhoSeq δ₁ r * (A₀.card : ℝ) ≤ (S.card : ℝ)) :
    (Fintype.card (↥(⨆ j : Fin r, K (cs j) : AddSubgroup G)) : ℝ) ≤
      (A₀.card : ℝ) * (M₁ / rhoSeq δ₁ T) ^ T := by
  let ρ_T : ℝ := rhoSeq δ₁ T
  have hmad := madiman_subgroup_sum_card_le S hS (fun j : Fin r => K (cs j))
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hA₀_pos : (0 : ℝ) < (A₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA₀)
  have hρT_pos : 0 < ρ_T := rhoSeq_pos hδ₁_pos T
  have hρT_le_r : ρ_T ≤ rhoSeq δ₁ r := rhoSeq_antitone hδ₁_pos hδ₁_le hr_le_T
  have hS_ge_ρT : ρ_T * (A₀.card : ℝ) ≤ (S.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hρT_le_r (le_of_lt hA₀_pos)) hS_card
  have hfactor : ∀ j : Fin r,
      (((S + (K (cs j) : Set G).toFinset).card : ℝ) / (S.card : ℝ)) ≤ M₁ / ρ_T := by
    intro j
    have hsub_sum : S + (K (cs j) : Set G).toFinset ⊆ A' (cs j) + (K (cs j) : Set G).toFinset :=
      Finset.add_subset_add_right (hS_A' j)
    have hnum1 : ((S + (K (cs j) : Set G).toFinset).card : ℝ) ≤ M₁ * ((A' (cs j)).card : ℝ) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_sum)) (hA'_sum (cs j) (hcs j))
    have hnum2 : M₁ * ((A' (cs j)).card : ℝ) ≤ M₁ * (A₀.card : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card (hA'_sub (cs j) (hcs j))))
        (by linarith)
    have hnum : ((S + (K (cs j) : Set G).toFinset).card : ℝ) ≤ M₁ * (A₀.card : ℝ) :=
      le_trans hnum1 hnum2
    rw [div_le_div_iff₀ hS_pos hρT_pos]
    calc
      ((S + (K (cs j) : Set G).toFinset).card : ℝ) * ρ_T
          ≤ (M₁ * (A₀.card : ℝ)) * ρ_T := mul_le_mul_of_nonneg_right hnum (le_of_lt hρT_pos)
      _ = M₁ * (ρ_T * (A₀.card : ℝ)) := by ring
      _ ≤ M₁ * (S.card : ℝ) := mul_le_mul_of_nonneg_left hS_ge_ρT (by linarith)
  have hprod_le :
      ∏ j : Fin r, (((S + (K (cs j) : Set G).toFinset).card : ℝ) / (S.card : ℝ)) ≤
        (M₁ / ρ_T) ^ r := by
    calc
      ∏ j : Fin r, (((S + (K (cs j) : Set G).toFinset).card : ℝ) / (S.card : ℝ))
          ≤ ∏ _j : Fin r, (M₁ / ρ_T) :=
            Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => hfactor j)
      _ = (M₁ / ρ_T) ^ r := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbase_ge_one : 1 ≤ M₁ / ρ_T := by
    rw [one_le_div hρT_pos]
    exact le_trans (rhoSeq_le_one hδ₁_pos hδ₁_le T) hM₁
  have hpow_le : (M₁ / ρ_T) ^ r ≤ (M₁ / ρ_T) ^ T := pow_le_pow_right₀ hbase_ge_one hr_le_T
  have hS_le_A₀ : (S.card : ℝ) ≤ (A₀.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS_sub)
  calc
    (Fintype.card (↥(⨆ j : Fin r, K (cs j) : AddSubgroup G)) : ℝ)
        ≤ (S.card : ℝ) *
            ∏ j : Fin r, (((S + (K (cs j) : Set G).toFinset).card : ℝ) / (S.card : ℝ)) := hmad
    _ ≤ (S.card : ℝ) * (M₁ / ρ_T) ^ r := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hS_pos)
    _ ≤ (A₀.card : ℝ) * (M₁ / ρ_T) ^ T :=
          mul_le_mul hS_le_A₀ hpow_le (by positivity) (le_of_lt hA₀_pos)

private lemma greedy_extract_aux
    {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq ι]
    (hMG : 2 ≤ Fintype.card G)
    (A₀ : Finset G) (hA₀ : A₀.Nonempty)
    (C'' : Finset ι) (ν : ι → ℝ)
    (hν_nonneg : ∀ c ∈ C'', 0 ≤ ν c)
    (hν_pos : 0 < ∑ c ∈ C'', ν c)
    (K : ι → AddSubgroup G)
    (A' : ι → Finset G) (hA'_sub : ∀ c ∈ C'', A' c ⊆ A₀)
    (δ₁ M₁ : ℝ) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (hM₁ : 1 ≤ M₁)
    (hA'_sum : ∀ c ∈ C'', ((A' c + (K c : Set G).toFinset).card : ℝ) ≤ M₁ * ((A' c).card : ℝ))
    (τ : ℝ) (hτ_pos : 0 < τ) :
    let T : ℕ := Nat.floor (1 / τ)
    let ρ_T : ℝ := rhoSeq δ₁ T
    ∀ (k r : ℕ), r + k = T + 1 →
      ∀ (cs : Fin r → ι),
        (∀ j, cs j ∈ C'') →
        ∀ (S : Finset G),
          S.Nonempty → S ⊆ A₀ → (∀ j : Fin r, S ⊆ A' (cs j)) →
          rhoSeq δ₁ r * (A₀.card : ℝ) ≤ (S.card : ℝ) →
        ∀ (C : Finset ι),
          C ⊆ C'' →
          rhoSeq δ₁ r * (∑ c ∈ C'', ν c) ≤ ∑ c ∈ C, ν c →
          (∀ c ∈ C, gammaSeq δ₁ r * (S.card : ℝ) ≤ ((S ∩ A' c).card : ℝ)) →
          ((Fintype.card G : ℝ) ^ τ) ^ r ≤
            (Fintype.card (↥(⨆ j : Fin r, K (cs j) : AddSubgroup G)) : ℝ) →
        ∃ (H : AddSubgroup G) (C_tilde : Finset ι),
          C_tilde ⊆ C'' ∧
          (1 / 2 : ℝ) * (4 : ℝ) ^ (-(T : ℤ)) * ρ_T * (∑ c ∈ C'', ν c) ≤ ∑ c ∈ C_tilde, ν c ∧
          (∀ c ∈ C_tilde, (Fintype.card (↥(H ⊔ K c)) : ℝ) ≤
            ((Fintype.card G : ℝ) ^ τ) * (Fintype.card H : ℝ)) ∧
          (Fintype.card H : ℝ) ≤ (A₀.card : ℝ) * (M₁ / ρ_T) ^ T := by
  intro T ρ_T k
  induction k with
  | zero =>
    intro r hr cs _ _ _ _ _ _ _ _ _ _ hH_grow
    have hr_eq : r = T + 1 := by omega
    subst hr_eq
    exact (greedy_budget_contradiction hMG hτ_pos (⨆ j : Fin (T + 1), K (cs j)) hH_grow).elim
  | succ k ih =>
    intro r hr cs hcs S hS hS_sub hS_A' hS_card C hC_sub hC_wt hC_dense hH_grow
    have hr_le_T : r ≤ T := by omega
    let H : AddSubgroup G := ⨆ j : Fin r, K (cs j)
    let C_good : Finset ι := C.filter (fun c =>
      (Fintype.card (↥(H ⊔ K c)) : ℝ) ≤ ((Fintype.card G : ℝ) ^ τ) * (Fintype.card H : ℝ))
    let C_bad : Finset ι := C.filter (fun c =>
      ¬ ((Fintype.card (↥(H ⊔ K c)) : ℝ) ≤ ((Fintype.card G : ℝ) ^ τ) * (Fintype.card H : ℝ)))
    have hsplit : ∑ c ∈ C_good, ν c + ∑ c ∈ C_bad, ν c = ∑ c ∈ C, ν c :=
      Finset.sum_filter_add_sum_filter_not C _ ν
    by_cases hgood : (1 / 2 : ℝ) * (∑ c ∈ C, ν c) ≤ ∑ c ∈ C_good, ν c
    · refine ⟨H, C_good, Finset.Subset.trans (Finset.filter_subset _ _) hC_sub, ?_, ?_, ?_⟩
      · have hρ_le : ρ_T ≤ rhoSeq δ₁ r := rhoSeq_antitone hδ₁_pos hδ₁_le hr_le_T
        have h4_le : (4 : ℝ) ^ (-(T : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
        have hρT_pos : 0 < ρ_T := rhoSeq_pos hδ₁_pos T
        calc
          (1 / 2 : ℝ) * (4 : ℝ) ^ (-(T : ℤ)) * ρ_T * (∑ c ∈ C'', ν c)
              ≤ (1 / 2 : ℝ) * 1 * ρ_T * (∑ c ∈ C'', ν c) := by
                have hnonneg : 0 ≤ (1 / 2 : ℝ) * ρ_T * (∑ c ∈ C'', ν c) := by positivity
                nlinarith
          _ = (1 / 2 : ℝ) * (ρ_T * (∑ c ∈ C'', ν c)) := by ring
          _ ≤ (1 / 2 : ℝ) * (rhoSeq δ₁ r * (∑ c ∈ C'', ν c)) := by nlinarith
          _ ≤ (1 / 2 : ℝ) * (∑ c ∈ C, ν c) := by linarith
          _ ≤ ∑ c ∈ C_good, ν c := hgood
      · intro c hc
        exact (Finset.mem_filter.mp hc).2
      · exact greedy_stop_card_bound A₀ S hA₀ hS hS_sub C'' K A' hA'_sub
          δ₁ M₁ hδ₁_pos hδ₁_le hM₁ hA'_sum hr_le_T cs hcs hS_A' hS_card
    · have hbad_gt : (1 / 2 : ℝ) * (∑ c ∈ C, ν c) < ∑ c ∈ C_bad, ν c := by linarith
      have hC_pos : 0 < ∑ c ∈ C, ν c :=
        lt_of_lt_of_le (mul_pos (rhoSeq_pos hδ₁_pos r) hν_pos) hC_wt
      have hbad_pos : 0 < ∑ c ∈ C_bad, ν c := by linarith
      have hbad_sub_C : C_bad ⊆ C := Finset.filter_subset _ _
      have hbad_sub : C_bad ⊆ C'' := Finset.Subset.trans hbad_sub_C hC_sub
      have hbad_nonneg : ∀ c ∈ C_bad, 0 ≤ ν c := fun c hc => hν_nonneg c (hbad_sub hc)
      have hbad_dense : ∀ c ∈ C_bad, gammaSeq δ₁ r * (S.card : ℝ) ≤ ((S ∩ A' c).card : ℝ) :=
        fun c hc => hC_dense c (hbad_sub_C hc)
      obtain ⟨c_star, hc_star, hS_next_ne, hS_next_card, hC_next_wt⟩ :=
        weighted_cauchy_schwarz_intersection_step C_bad ν hbad_nonneg hbad_pos S hS A'
          (gammaSeq δ₁ r) (gammaSeq_pos hδ₁_pos r) (gammaSeq_le_one hδ₁_pos hδ₁_le r) hbad_dense
      let cs_next : Fin (r + 1) → ι := Fin.snoc (α := fun _ => ι) cs c_star
      let S_next : Finset G := S ∩ A' c_star
      let C_next : Finset ι := C_bad.filter (fun c =>
        ((gammaSeq δ₁ r) ^ 2 / 2) * (S_next.card : ℝ) ≤ ((S_next ∩ A' c).card : ℝ))
      have hcs_next : ∀ j : Fin (r + 1), cs_next j ∈ C'' := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [cs_next, Fin.snoc_last]; exact hbad_sub hc_star
        · simp only [cs_next, Fin.snoc_castSucc]; exact hcs i
      have hS_next_sub : S_next ⊆ A₀ := Finset.Subset.trans Finset.inter_subset_left hS_sub
      have hS_next_A' : ∀ j : Fin (r + 1), S_next ⊆ A' (cs_next j) := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [cs_next, Fin.snoc_last]; exact Finset.inter_subset_right
        · simp only [cs_next, Fin.snoc_castSucc]
          exact Finset.Subset.trans Finset.inter_subset_left (hS_A' i)
      have hS_next_rho : rhoSeq δ₁ (r + 1) * (A₀.card : ℝ) ≤ (S_next.card : ℝ) := by
        calc
          rhoSeq δ₁ (r + 1) * (A₀.card : ℝ)
              ≤ ((gammaSeq δ₁ r) ^ 2 * rhoSeq δ₁ r) * (A₀.card : ℝ) :=
                mul_le_mul_of_nonneg_right (rhoSeq_succ_le_gamma_sq δ₁ hδ₁_pos r) (Nat.cast_nonneg _)
          _ = (gammaSeq δ₁ r) ^ 2 * (rhoSeq δ₁ r * (A₀.card : ℝ)) := by ring
          _ ≤ (gammaSeq δ₁ r) ^ 2 * (S.card : ℝ) :=
                mul_le_mul_of_nonneg_left hS_card (sq_nonneg _)
          _ ≤ (S_next.card : ℝ) := hS_next_card
      have hC_next_sub : C_next ⊆ C'' :=
        Finset.Subset.trans (Finset.filter_subset _ _) hbad_sub
      have hC_next_rho : rhoSeq δ₁ (r + 1) * (∑ c ∈ C'', ν c) ≤ ∑ c ∈ C_next, ν c := by
        have hγ2_nonneg : 0 ≤ (gammaSeq δ₁ r) ^ 2 / 2 := by positivity
        calc
          rhoSeq δ₁ (r + 1) * (∑ c ∈ C'', ν c)
              = ((gammaSeq δ₁ r) ^ 2 / 2) * ((1 / 2) * (rhoSeq δ₁ r * (∑ c ∈ C'', ν c))) := by
                rw [rhoSeq_succ]; ring
          _ ≤ ((gammaSeq δ₁ r) ^ 2 / 2) * ((1 / 2) * (∑ c ∈ C, ν c)) :=
                mul_le_mul_of_nonneg_left (by linarith) hγ2_nonneg
          _ ≤ ((gammaSeq δ₁ r) ^ 2 / 2) * (∑ c ∈ C_bad, ν c) :=
                mul_le_mul_of_nonneg_left (le_of_lt hbad_gt) hγ2_nonneg
          _ ≤ ∑ c ∈ C_next, ν c := hC_next_wt
      have hC_next_dense : ∀ c ∈ C_next,
          gammaSeq δ₁ (r + 1) * (S_next.card : ℝ) ≤ ((S_next ∩ A' c).card : ℝ) := by
        intro c hc
        rw [gammaSeq_succ]
        exact (Finset.mem_filter.mp hc).2
      have hH_next_grow : ((Fintype.card G : ℝ) ^ τ) ^ (r + 1) ≤
          (Fintype.card (↥(⨆ j : Fin (r + 1), K (cs_next j) : AddSubgroup G)) : ℝ) := by
        have hiSup_eq : (⨆ j : Fin (r + 1), K (cs_next j)) = H ⊔ K c_star :=
          iSup_fin_snoc K cs c_star
        have hcard_eq :
            Fintype.card (↥(⨆ j : Fin (r + 1), K (cs_next j) : AddSubgroup G)) =
              Fintype.card (↥(H ⊔ K c_star)) := by
          rw [hiSup_eq]
        rw [hcard_eq]
        have hbad_lt : ((Fintype.card G : ℝ) ^ τ) * (Fintype.card H : ℝ) <
            (Fintype.card (↥(H ⊔ K c_star)) : ℝ) :=
          not_le.mp (Finset.mem_filter.mp hc_star).2
        have hMG_rpow_nonneg : 0 ≤ (Fintype.card G : ℝ) ^ τ := by positivity
        rw [pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_left hH_grow hMG_rpow_nonneg) (le_of_lt hbad_lt)
      exact ih (r + 1) (by omega) cs_next hcs_next S_next hS_next_ne hS_next_sub hS_next_A'
        hS_next_rho C_next hC_next_sub hC_next_rho hC_next_dense hH_next_grow

/-- **Link 1 Step 3 (Weighted Greedy Subgroup Extraction)**:
Given a finite abelian group `G` (`|G| ≥ 2`), a nonempty subset `A₀ ⊆ G`, a weighted family
`(C'', ν)` of dense subsets `A' c ⊆ A₀` (`|A' c| ≥ δ₁ |A₀|`) with bounded subgroup-sum doubling
`|A' c + K c| ≤ M₁ |A' c|`, and a growth exponent `τ > 0`, setting `T := ⌊1 / τ⌋` and
`ρ_T := (δ₁ / 2) ^ (2 ^ (T + 1) - 2)`, there exist a subgroup `H ≤ G` and a heavy subfamily
`C_tilde ⊆ C''` such that:
1. `∑ c ∈ C_tilde, ν c ≥ (1/2) * 4^{-T} * ρ_T * ∑ c ∈ C'', ν c`;
2. `|H + K c| ≤ |G|^τ * |H|` for all `c ∈ C_tilde`;
3. `|H| ≤ |A₀| * (M₁ / ρ_T)^T`. -/
theorem weighted_greedy_subgroup_extraction
    {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq ι]
    (hMG : 2 ≤ Fintype.card G)
    (A₀ : Finset G) (hA₀ : A₀.Nonempty)
    (C'' : Finset ι) (ν : ι → ℝ)
    (hν_nonneg : ∀ c ∈ C'', 0 ≤ ν c)
    (hν_pos : 0 < ∑ c ∈ C'', ν c)
    (K : ι → AddSubgroup G)
    (A' : ι → Finset G) (hA'_sub : ∀ c ∈ C'', A' c ⊆ A₀)
    (δ₁ M₁ : ℝ) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (hM₁ : 1 ≤ M₁)
    (hA'_card : ∀ c ∈ C'', δ₁ * (A₀.card : ℝ) ≤ ((A' c).card : ℝ))
    (hA'_sum : ∀ c ∈ C'', ((A' c + (K c : Set G).toFinset).card : ℝ) ≤ M₁ * ((A' c).card : ℝ))
    (τ : ℝ) (hτ_pos : 0 < τ) :
    let T : ℕ := Nat.floor (1 / τ)
    let ρ_T : ℝ := (δ₁ / 2) ^ (2 ^ (T + 1) - 2)
    ∃ (H : AddSubgroup G) (C_tilde : Finset ι),
      C_tilde ⊆ C'' ∧
      (1 / 2 : ℝ) * (4 : ℝ) ^ (-(T : ℤ)) * ρ_T * (∑ c ∈ C'', ν c) ≤ ∑ c ∈ C_tilde, ν c ∧
      (∀ c ∈ C_tilde, (Fintype.card (↥(H ⊔ K c)) : ℝ) ≤
        ((Fintype.card G : ℝ) ^ τ) * (Fintype.card H : ℝ)) ∧
      (Fintype.card H : ℝ) ≤ (A₀.card : ℝ) * (M₁ / ρ_T) ^ T := by
  exact greedy_extract_aux hMG A₀ hA₀ C'' ν hν_nonneg hν_pos K A' hA'_sub
    δ₁ M₁ hδ₁_pos hδ₁_le hM₁ hA'_sum τ hτ_pos (Nat.floor (1 / τ) + 1) 0 (by omega)
    Fin.elim0 (fun j => j.elim0) A₀ hA₀ Finset.Subset.rfl (fun j => j.elim0)
    (by rw [rhoSeq_zero, one_mul]) C'' Finset.Subset.rfl
    (by rw [rhoSeq_zero, one_mul])
    (by
      intro c hc
      rw [gammaSeq_zero, Finset.inter_eq_right.mpr (hA'_sub c hc)]
      exact hA'_card c hc)
    (by
      rw [pow_zero]
      have hcard : Fintype.card (↥(⨆ j : Fin 0, K (Fin.elim0 j) : AddSubgroup G)) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨0, AddSubgroup.zero_mem _⟩, fun ⟨x, hx⟩ => ?_⟩
        ext
        rw [iSup_of_empty] at hx
        exact AddSubgroup.mem_bot.mp hx
      rw [hcard, Nat.cast_one])

end WeightedGreedy

/-!
## Part 1C: Link 1 Step 4 — Coset Cauchy-Schwarz Pair Count
-/

section CosetCauchySchwarz

private lemma sq_sum_le_card_mul_sum_sq_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x : α, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x
      calc
        ∑ y ∈ s, (f x - f y) ^ 2
            = ∑ y ∈ s, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) := by
              apply Finset.sum_congr rfl; intro y _; ring
        _ = (∑ _y ∈ s, (f x) ^ 2) - (∑ y ∈ s, 2 * f x * f y) + ∑ y ∈ s, (f y) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 2
              rw [Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * f x * (∑ y ∈ s, f y) =
        2 * (∑ x ∈ s, f x) * (∑ y ∈ s, f y) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hmid]
    ring
  linarith only [hnn, hexp]

/-- **Link 1 Step 4 (Coset Cauchy-Schwarz Pair Count)**:
If `B'_c ⊆ B₀` lies in a single `c⁻¹ K_c`-coset where `|H ⊔ K_c| ≤ M_coset * |H|` and `c` is a
unit in `TruncRing F m`, then at least `|B'_c|^2 / M_coset` pairs `(b₁, b₂) ∈ B₀ × B₀` satisfy
`c * (b₁ - b₂) ∈ H`. -/
theorem coset_cs_pair_count {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (H K_c : AddSubgroup (TruncRing F m)) (B₀ B'_c : Finset (TruncRing F m))
    (hB'_sub : B'_c ⊆ B₀) (hB'_ne : B'_c.Nonempty)
    (c : TruncRing F m) (hu : IsUnit c)
    (hdiff : ∀ b₁ ∈ B'_c, ∀ b₂ ∈ B'_c, c * (b₁ - b₂) ∈ K_c)
    {M_coset : ℝ} (hM_pos : 0 < M_coset)
    (hjoin : (Fintype.card ↥(H ⊔ K_c) : ℝ) ≤ M_coset * (Fintype.card H : ℝ)) :
    (B'_c.card : ℝ) ^ 2 / M_coset ≤
      (((B₀ ×ˢ B₀).filter (fun p => c * (p.1 - p.2) ∈ H)).card : ℝ) := by
  obtain ⟨b₀, hb₀⟩ := hB'_ne
  set u : (TruncRing F m)ˣ := hu.unit
  have hc : (u : TruncRing F m) = c := hu.unit_spec
  let U : Finset (TruncRing F m) := B'_c.image (fun b => c * (b - b₀))
  have hshift_inj : Function.Injective (fun b : TruncRing F m => c * (b - b₀)) := by
    intro b₁ b₂ h
    dsimp only at h
    have h1 : b₁ - b₀ = b₂ - b₀ := by
      calc b₁ - b₀
          = ((u⁻¹ : (TruncRing F m)ˣ) : TruncRing F m) * (c * (b₁ - b₀)) := by
            rw [← hc, ← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : (TruncRing F m)ˣ) : TruncRing F m) * (c * (b₂ - b₀)) := by rw [h]
        _ = b₂ - b₀ := by rw [← hc, ← mul_assoc, Units.inv_mul, one_mul]
    exact sub_left_inj.mp h1
  have hU_card : U.card = B'_c.card := Finset.card_image_of_injective B'_c hshift_inj
  let Hfin : Finset (TruncRing F m) := (H : Set (TruncRing F m)).toFinset
  have hHfin_card : Hfin.card = Fintype.card H := by
    rw [Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
  have hH_pos : (0 : ℝ) < (Hfin.card : ℝ) := by
    rw [hHfin_card]
    have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hUH_sub : U + Hfin ⊆ ((H ⊔ K_c : AddSubgroup (TruncRing F m)) : Set _).toFinset := by
    intro s hs
    rcases Finset.mem_add.mp hs with ⟨x, hx, h, hh, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    rw [Set.mem_toFinset, SetLike.mem_coe] at hh ⊢
    exact (H ⊔ K_c).add_mem (le_sup_right (a := H) (b := K_c) (hdiff b hb b₀ hb₀))
      (le_sup_left (a := H) (b := K_c) hh)
  have hUH_card : ((U + Hfin).card : ℝ) ≤ M_coset * (Hfin.card : ℝ) := by
    have h1 : (U + Hfin).card ≤ Fintype.card ↥(H ⊔ K_c) := by
      calc (U + Hfin).card
          ≤ (((H ⊔ K_c : AddSubgroup (TruncRing F m)) : Set _).toFinset).card :=
            Finset.card_le_card hUH_sub
        _ = Fintype.card ↥(H ⊔ K_c) := by
            rw [Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
    have h1r : ((U + Hfin).card : ℝ) ≤ (Fintype.card ↥(H ⊔ K_c) : ℝ) := by exact_mod_cast h1
    rw [hHfin_card]
    exact le_trans h1r hjoin
  let rep : TruncRing F m → ℕ := fun s => ((U ×ˢ Hfin).filter (fun p => p.1 + p.2 = s)).card
  have hsum_rep : ∑ s ∈ U + Hfin, rep s = U.card * Hfin.card := by
    simp only [rep, Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ p ∈ U ×ˢ Hfin, (∑ s ∈ U + Hfin, if p.1 + p.2 = s then 1 else 0) = 1 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.sum_ite_eq]
      simp [Finset.add_mem_add h1 h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product]
  have hE_nat : ∑ s ∈ U + Hfin, (rep s) ^ 2 =
      Hfin.card * ((U ×ˢ U).filter (fun p => p.1 - p.2 ∈ H)).card := by
    have hrep_eq : ∀ s : TruncRing F m,
        rep s = (U.filter (fun x => s - x ∈ Hfin)).card := by
      intro s
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨hp.1.1, ?_⟩
        have : s - p.1 = p.2 := by rw [← hp.2]; abel
        rw [this]; exact hp.1.2
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        have h2 : p₁.2 = p₂.2 := by
          have := hp₁.2.trans hp₂.2.symm
          rw [h] at this
          exact add_left_cancel this
        exact Prod.ext h h2
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
        exact ⟨(x, s - x), ⟨⟨hx.1, hx.2⟩, add_sub_cancel x s⟩, rfl⟩
    have hsq_eq : ∀ s ∈ U + Hfin, (rep s) ^ 2 =
        ((U ×ˢ U).filter (fun p => s - p.1 ∈ Hfin ∧ s - p.2 ∈ Hfin)).card := by
      intro s _
      rw [sq, hrep_eq s, ← Finset.card_product]
      congr 1
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_product, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl hsq_eq]
    have hswap : ∑ s ∈ U + Hfin, ((U ×ˢ U).filter (fun p => s - p.1 ∈ Hfin ∧ s - p.2 ∈ Hfin)).card =
        ∑ p ∈ U ×ˢ U, ((U + Hfin).filter (fun s => s - p.1 ∈ Hfin ∧ s - p.2 ∈ Hfin)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hfiber : ∀ p ∈ U ×ˢ U,
        ((U + Hfin).filter (fun s => s - p.1 ∈ Hfin ∧ s - p.2 ∈ Hfin)).card =
          if p.1 - p.2 ∈ H then Hfin.card else 0 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
      split_ifs with hdiffH
      · apply Finset.card_bij (fun s _ => s - p.1)
        · intro s hs
          exact (Finset.mem_filter.mp hs).2.1
        · intro s₁ _ s₂ _ h
          exact sub_left_inj.mp h
        · intro h hh
          refine ⟨p.1 + h, ?_, by abel⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.add_mem_add hp1 hh, by simpa using hh, ?_⟩
          rw [Set.mem_toFinset, SetLike.mem_coe] at hh ⊢
          have heq : p.1 + h - p.2 = (p.1 - p.2) + h := by abel
          rw [heq]
          exact H.add_mem hdiffH hh
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ hboth
        apply hdiffH
        have h1 : s - p.1 ∈ H := by simpa [Hfin, Set.mem_toFinset] using hboth.1
        have h2 : s - p.2 ∈ H := by simpa [Hfin, Set.mem_toFinset] using hboth.2
        have heq : p.1 - p.2 = (s - p.2) - (s - p.1) := by abel
        rw [heq]
        exact H.sub_mem h2 h1
    rw [Finset.sum_congr rfl hfiber, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcs := sq_sum_le_card_mul_sum_sq_finset (U + Hfin) (fun s => (rep s : ℝ))
  have hsum_rep_r : ∑ s ∈ U + Hfin, (rep s : ℝ) = (U.card : ℝ) * (Hfin.card : ℝ) := by
    exact_mod_cast hsum_rep
  have hE_r : ∑ s ∈ U + Hfin, (rep s : ℝ) ^ 2 =
      (Hfin.card : ℝ) * (((U ×ˢ U).filter (fun p => p.1 - p.2 ∈ H)).card : ℝ) := by
    exact_mod_cast hE_nat
  rw [hsum_rep_r, hE_r] at hcs
  have hpair_eq : ((U ×ˢ U).filter (fun p => p.1 - p.2 ∈ H)).card =
      ((B'_c ×ˢ B'_c).filter (fun p => c * (p.1 - p.2) ∈ H)).card := by
    symm
    apply Finset.card_bij (fun p _ => (c * (p.1 - b₀), c * (p.2 - b₀)))
    · intro p hp
      simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
      refine ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, ?_⟩
      have heq : c * (p.1 - b₀) - c * (p.2 - b₀) = c * (p.1 - p.2) := by ring
      rw [heq]; exact hp.2
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hshift_inj h.1) (hshift_inj h.2)
    · intro q hq
      simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
      rcases hq.1.1 with ⟨b₁, hb₁, hq1⟩
      rcases hq.1.2 with ⟨b₂, hb₂, hq2⟩
      refine ⟨(b₁, b₂), ⟨⟨hb₁, hb₂⟩, ?_⟩, Prod.ext hq1 hq2⟩
      have heq : c * (b₁ - b₂) = q.1 - q.2 := by rw [← hq1, ← hq2]; ring
      rw [heq]; exact hq.2
  have hpair_le : (((U ×ˢ U).filter (fun p => p.1 - p.2 ∈ H)).card : ℝ) ≤
      (((B₀ ×ˢ B₀).filter (fun p => c * (p.1 - p.2) ∈ H)).card : ℝ) := by
    rw [hpair_eq]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.product_subset_product hB'_sub hB'_sub))
  have hcomb : (B'_c.card : ℝ) ^ 2 * (Hfin.card : ℝ) ^ 2 ≤
      (M_coset * (((B₀ ×ˢ B₀).filter (fun p => c * (p.1 - p.2) ∈ H)).card : ℝ)) *
        (Hfin.card : ℝ) ^ 2 := by
    rw [← hU_card, ← mul_pow]
    calc ((U.card : ℝ) * (Hfin.card : ℝ)) ^ 2
        ≤ ((U + Hfin).card : ℝ) *
            ((Hfin.card : ℝ) * (((U ×ˢ U).filter (fun p => p.1 - p.2 ∈ H)).card : ℝ)) := hcs
      _ ≤ (M_coset * (Hfin.card : ℝ)) *
            ((Hfin.card : ℝ) * (((B₀ ×ˢ B₀).filter (fun p => c * (p.1 - p.2) ∈ H)).card : ℝ)) :=
          mul_le_mul hUH_card (mul_le_mul_of_nonneg_left hpair_le (le_of_lt hH_pos))
            (by positivity) (by positivity)
      _ = (M_coset * (((B₀ ×ˢ B₀).filter (fun p => c * (p.1 - p.2) ∈ H)).card : ℝ)) *
            (Hfin.card : ℝ) ^ 2 := by ring
  have hcancel : (B'_c.card : ℝ) ^ 2 ≤
      M_coset * (((B₀ ×ˢ B₀).filter (fun p => c * (p.1 - p.2) ∈ H)).card : ℝ) :=
    le_of_mul_le_mul_right hcomb (by positivity)
  rw [div_le_iff₀ hM_pos]
  linarith only [hcancel]

end CosetCauchySchwarz

/-!
## Part 2: Link 2 — σ-Shrinking Greedy Intersection
-/

section SigmaShrinking

private lemma card_eq_card_mul_card_of_surjective_ker_equiv {A B K : Type*}
    [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [Fintype K]
    (φ : A →+ B) (hsurj : Function.Surjective φ) (e : φ.ker ≃ K) :
    Fintype.card A = Fintype.card B * Fintype.card K := by
  have hfib : ∀ b : B, (Finset.univ.filter (fun a : A => φ a = b)).card = Fintype.card K := by
    intro b
    obtain ⟨a₀, rfl⟩ := hsurj b
    rw [← Fintype.card_coe]
    let e₁ : {a : A // a ∈ Finset.univ.filter (fun a : A => φ a = φ a₀)} ≃ φ.ker :=
      { toFun := fun a => ⟨a.1 - a₀, by
          rw [AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp a.2).2, sub_self]⟩
        invFun := fun k => ⟨a₀ + k.1, by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [map_add, AddMonoidHom.mem_ker.mp k.2, add_zero]⟩⟩
        left_inv := fun a => Subtype.ext (add_sub_cancel a₀ a.1)
        right_inv := fun k => Subtype.ext (add_sub_cancel_left a₀ k.1) }
    exact Fintype.card_congr (e₁.trans e)
  have hsum : Fintype.card A = ∑ b : B, (Finset.univ.filter (fun a : A => φ a = b)).card := by
    rw [← Finset.card_univ]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ a : A, (∑ b : B, if φ a = b then 1 else 0) = 1 := fun a => by
      rw [Finset.sum_ite_eq]
      simp
    simp [h1]
  rw [hsum]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Exact subgroup product identity: `|W₁| * |W₂| = |W₁ ⊔ W₂| * |W₁ ⊓ W₂|`. -/
theorem card_mul_eq_card_sup_mul_card_inf {G : Type*} [AddCommGroup G] [Fintype G]
    (W₁ W₂ : AddSubgroup G) :
    Fintype.card W₁ * Fintype.card W₂ =
      Fintype.card ↥(W₁ ⊔ W₂) * Fintype.card ↥(W₁ ⊓ W₂) := by
  let φ : W₁ × W₂ →+ ↥(W₁ ⊔ W₂) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1,
        (W₁ ⊔ W₂).add_mem (le_sup_left (a := W₁) (b := W₂) p.1.2)
          (le_sup_right (a := W₁) (b := W₂) p.2.2)⟩
      map_zero' := Subtype.ext (add_zero 0)
      map_add' := fun p q => Subtype.ext (by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1)
        abel) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    rcases AddSubgroup.mem_sup.mp hz with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    exact ⟨(⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩), Subtype.ext rfl⟩
  have hker_equiv : φ.ker ≃ ↥(W₁ ⊓ W₂) :=
    { toFun := fun k => ⟨k.1.1.1, k.1.1.2, by
        have h0 : k.1.1.1 + k.1.2.1 = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp k.2)
        have heq : k.1.1.1 = -k.1.2.1 := eq_neg_of_add_eq_zero_left h0
        rw [heq]
        exact W₂.neg_mem k.1.2.2⟩
      invFun := fun w => ⟨(⟨w.1, w.2.1⟩, ⟨-w.1, W₂.neg_mem w.2.2⟩), by
        rw [AddMonoidHom.mem_ker]
        exact Subtype.ext (add_neg_cancel w.1)⟩
      left_inv := fun ⟨⟨w₁, w₂⟩, hk⟩ => by
        have h0 : w₁.1 + w₂.1 = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hk)
        have h2 : w₂.1 = -w₁.1 := eq_neg_of_add_eq_zero_right h0
        exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext h2.symm))
      right_inv := fun _ => Subtype.ext rfl }
  have hcard := card_eq_card_mul_card_of_surjective_ker_equiv φ hsurj hker_equiv
  rw [Fintype.card_prod] at hcard
  exact hcard

/-- Exact First Isomorphism fiber identity for `v ↦ d * v (mod H)`:
`|V| * |H| = |d · V ⊔ H| * |V ⊓ d⁻¹ H|`. -/
theorem card_mul_eq_card_map_sup_mul_card_inf_comap {R : Type*} [CommRing R] [Fintype R]
    (V H : AddSubgroup R) (d : R) :
    Fintype.card V * Fintype.card H =
      Fintype.card ↥(V.map (AddMonoidHom.mulLeft d) ⊔ H) *
        Fintype.card ↥(V ⊓ H.comap (AddMonoidHom.mulLeft d)) := by
  let L : R →+ R := AddMonoidHom.mulLeft d
  let φ : V × H →+ ↥(V.map L ⊔ H) :=
    { toFun := fun p => ⟨d * p.1.1 + p.2.1,
        (V.map L ⊔ H).add_mem (le_sup_left (a := V.map L) (b := H) ⟨p.1.1, p.1.2, rfl⟩)
          (le_sup_right (a := V.map L) (b := H) p.2.2)⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun p q => Subtype.ext (by
        change d * (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (d * p.1.1 + p.2.1) + (d * q.1.1 + q.2.1)
        ring) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    rcases AddSubgroup.mem_sup.mp hz with ⟨x, hx, h, hh, rfl⟩
    rcases hx with ⟨v, hv, rfl⟩
    exact ⟨(⟨v, hv⟩, ⟨h, hh⟩), Subtype.ext rfl⟩
  have hker_equiv : φ.ker ≃ ↥(V ⊓ H.comap L) :=
    { toFun := fun k => ⟨k.1.1.1, k.1.1.2, by
        have h0 : d * k.1.1.1 + k.1.2.1 = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp k.2)
        have heq : d * k.1.1.1 = -k.1.2.1 := eq_neg_of_add_eq_zero_left h0
        change d * k.1.1.1 ∈ H
        rw [heq]
        exact H.neg_mem k.1.2.2⟩
      invFun := fun v => ⟨(⟨v.1, v.2.1⟩, ⟨-(d * v.1), H.neg_mem v.2.2⟩), by
        rw [AddMonoidHom.mem_ker]
        exact Subtype.ext (add_neg_cancel (d * v.1))⟩
      left_inv := fun ⟨⟨v, h⟩, hk⟩ => by
        have h0 : d * v.1 + h.1 = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hk)
        have h2 : h.1 = -(d * v.1) := eq_neg_of_add_eq_zero_right h0
        exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext h2.symm))
      right_inv := fun _ => Subtype.ext rfl }
  have hcard := card_eq_card_mul_card_of_surjective_ker_equiv φ hsurj hker_equiv
  rw [Fintype.card_prod] at hcard
  exact hcard

private lemma sigma_shrinking_aux
    {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : AddSubgroup (TruncRing (ZMod p) m))
    (B₀ : Finset (TruncRing (ZMod p) m)) (hB₀ : B₀.Nonempty)
    (C_tilde : Finset (TruncRing (ZMod p) m))
    (ν_C : TruncRing (ZMod p) m → ℝ)
    (hν_nonneg : ∀ c ∈ C_tilde, 0 ≤ ν_C c)
    (hν_pos : 0 < ∑ c ∈ C_tilde, ν_C c)
    (σ τ₁ : ℝ) (hσ_pos : 0 < σ)
    (hpair : ∀ c ∈ C_tilde,
      (p : ℝ) ^ (-2 * τ₁ * (m : ℝ)) * (B₀.card : ℝ) ^ 2 ≤
        (((B₀ ×ˢ B₀).filter (fun q => c * (q.1 - q.2) ∈ H)).card : ℝ)) :
    let J : ℕ := Nat.floor (1 / σ) + 1
    let η : ℝ := (p : ℝ) ^ (-2 * τ₁ * (m : ℝ))
    ∀ (k j : ℕ), j + k = J →
      ∀ (V : AddSubgroup (TruncRing (ZMod p) m))
        (C_j : Finset (TruncRing (ZMod p) m)),
        C_j ⊆ C_tilde →
        (∀ c ∈ C_j, c ∈ V) →
        ((1 / 2 : ℝ) * η) ^ j * (∑ c ∈ C_tilde, ν_C c) ≤ ∑ c ∈ C_j, ν_C c →
        (Fintype.card V : ℝ) ≤ (p : ℝ) ^ ((1 - (j : ℝ) * σ) * (m : ℝ)) →
        ∃ (j_out : ℕ) (V_out : AddSubgroup (TruncRing (ZMod p) m))
          (C_fin : Finset (TruncRing (ZMod p) m))
          (b_star : TruncRing (ZMod p) m)
          (B_good : Finset (TruncRing (ZMod p) m)),
          j_out < J ∧
          C_fin ⊆ C_tilde ∧
          (∀ c ∈ C_fin, c ∈ V_out) ∧
          ((1 / 2 : ℝ) * η) ^ j_out * (∑ c ∈ C_tilde, ν_C c) ≤ ∑ c ∈ C_fin, ν_C c ∧
          b_star ∈ B₀ ∧
          B_good ⊆ B₀ ∧
          (1 / 2 : ℝ) * η * (B₀.card : ℝ) ≤ (B_good.card : ℝ) ∧
          (∀ b ∈ B_good,
            (Fintype.card ↥(V_out.map (AddMonoidHom.mulLeft (b - b_star)) ⊔ H) : ℝ) ≤
              (p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card H : ℝ)) := by
  intro J η k
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hp_pos _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hB₀_pos : (0 : ℝ) < (B₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB₀)
  induction k with
  | zero =>
    intro j hj V _ _ _ _ hV_card
    have hj_eq : j = J := by omega
    subst hj_eq
    exfalso
    have hfl : 1 / σ < (J : ℝ) := by
      dsimp only [J]
      push_cast
      exact Nat.lt_floor_add_one (1 / σ)
    have hJσ : 1 < (J : ℝ) * σ := by
      have hmul := mul_lt_mul_of_pos_right hfl hσ_pos
      rwa [one_div_mul_cancel (ne_of_gt hσ_pos)] at hmul
    have hexp_neg : (1 - (J : ℝ) * σ) * (m : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hm_pos
    have hpow_lt : (p : ℝ) ^ ((1 - (J : ℝ) * σ) * (m : ℝ)) < 1 := by
      calc (p : ℝ) ^ ((1 - (J : ℝ) * σ) * (m : ℝ))
          < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp_gt_one hexp_neg
        _ = 1 := Real.rpow_zero _
    have hV_ge_one : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      have : Nonempty V := ⟨⟨0, V.zero_mem⟩⟩
      exact_mod_cast (Fintype.card_pos (α := V))
    linarith
  | succ k ih =>
    intro j hj V C_j hCj_sub hCj_V hCj_wt hV_card
    have hj_lt : j < J := by omega
    let W_j : ℝ := ∑ c ∈ C_j, ν_C c
    have hWj_pos : 0 < W_j :=
      lt_of_lt_of_le (mul_pos (pow_pos (by positivity) j) hν_pos) hCj_wt
    have hCj_nonneg : ∀ c ∈ C_j, 0 ≤ ν_C c := fun c hc => hν_nonneg c (hCj_sub hc)
    -- Double counting over (c, b₂, b₁) ∈ C_j × B₀ × B₀
    have hdouble : η * (B₀.card : ℝ) ^ 2 * W_j ≤
        ∑ b₁ ∈ B₀, ∑ b₂ ∈ B₀, ∑ c ∈ C_j, if c * (b₂ - b₁) ∈ H then ν_C c else 0 := by
      have hinner : ∀ c ∈ C_j,
          (((B₀ ×ˢ B₀).filter (fun q => c * (q.1 - q.2) ∈ H)).card : ℝ) =
            ∑ b₂ ∈ B₀, ∑ b₁ ∈ B₀, if c * (b₂ - b₁) ∈ H then (1 : ℝ) else 0 := by
        intro c _
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro b₂ _
        apply Finset.sum_congr rfl
        intro b₁ _
        split_ifs <;> simp
      calc
        η * (B₀.card : ℝ) ^ 2 * W_j
            = ∑ c ∈ C_j, ν_C c * (η * (B₀.card : ℝ) ^ 2) := by
              dsimp only [W_j]; rw [← Finset.sum_mul, mul_comm]
        _ ≤ ∑ c ∈ C_j, ν_C c * (((B₀ ×ˢ B₀).filter (fun q => c * (q.1 - q.2) ∈ H)).card : ℝ) :=
              Finset.sum_le_sum fun c hc =>
                mul_le_mul_of_nonneg_left (hpair c (hCj_sub hc)) (hCj_nonneg c hc)
        _ = ∑ c ∈ C_j, ∑ b₂ ∈ B₀, ∑ b₁ ∈ B₀, if c * (b₂ - b₁) ∈ H then ν_C c else 0 := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [hinner c hc, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b₂ _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b₁ _
              split_ifs <;> simp
        _ = ∑ b₂ ∈ B₀, ∑ c ∈ C_j, ∑ b₁ ∈ B₀, if c * (b₂ - b₁) ∈ H then ν_C c else 0 :=
              Finset.sum_comm
        _ = ∑ b₂ ∈ B₀, ∑ b₁ ∈ B₀, ∑ c ∈ C_j, if c * (b₂ - b₁) ∈ H then ν_C c else 0 := by
              apply Finset.sum_congr rfl; intro b₂ _; exact Finset.sum_comm
        _ = ∑ b₁ ∈ B₀, ∑ b₂ ∈ B₀, ∑ c ∈ C_j, if c * (b₂ - b₁) ∈ H then ν_C c else 0 :=
              Finset.sum_comm
    -- Pigeonhole to select b_star ∈ B₀
    have hex_bstar : ∃ b_star ∈ B₀,
        η * (B₀.card : ℝ) * W_j ≤
          ∑ b ∈ B₀, ∑ c ∈ C_j, if c * (b - b_star) ∈ H then ν_C c else 0 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ b₁ ∈ B₀, (∑ b₂ ∈ B₀, ∑ c ∈ C_j, if c * (b₂ - b₁) ∈ H then ν_C c else 0) <
          ∑ _b₁ ∈ B₀, (η * (B₀.card : ℝ) * W_j) :=
        Finset.sum_lt_sum_of_nonempty hB₀ (fun b₁ hb₁ => hall b₁ hb₁)
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hrhs : (B₀.card : ℝ) * (η * (B₀.card : ℝ) * W_j) = η * (B₀.card : ℝ) ^ 2 * W_j := by ring
      linarith
    obtain ⟨b_star, hb_star, hstar_ge⟩ := hex_bstar
    let w : TruncRing (ZMod p) m → ℝ := fun b =>
      ∑ c ∈ C_j.filter (fun c => c * (b - b_star) ∈ H), ν_C c
    have hw_eq : ∀ b, w b = ∑ c ∈ C_j, if c * (b - b_star) ∈ H then ν_C c else 0 := fun b => by
      dsimp only [w]
      rw [Finset.sum_filter]
    have hw_le : ∀ b, w b ≤ W_j := fun b =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun c hc _ => hCj_nonneg c hc)
    let B_dense : Finset (TruncRing (ZMod p) m) :=
      B₀.filter (fun b => (1 / 2 : ℝ) * η * W_j ≤ w b)
    let B_rem : Finset (TruncRing (ZMod p) m) :=
      B₀.filter (fun b => ¬ ((1 / 2 : ℝ) * η * W_j ≤ w b))
    have hB_dense_card : (1 / 2 : ℝ) * η * (B₀.card : ℝ) ≤ (B_dense.card : ℝ) := by
      have hsplit : ∑ b ∈ B₀, w b = ∑ b ∈ B_dense, w b + ∑ b ∈ B_rem, w b :=
        (Finset.sum_filter_add_sum_filter_not B₀ _ w).symm
      have hpart1 : ∑ b ∈ B_dense, w b ≤ (B_dense.card : ℝ) * W_j := by
        calc ∑ b ∈ B_dense, w b
            ≤ ∑ _b ∈ B_dense, W_j := Finset.sum_le_sum (fun b _ => hw_le b)
          _ = (B_dense.card : ℝ) * W_j := by rw [Finset.sum_const, nsmul_eq_mul]
      have hpart2 : ∑ b ∈ B_rem, w b ≤ (B₀.card : ℝ) * ((1 / 2 : ℝ) * η * W_j) := by
        have h1 : ∑ b ∈ B_rem, w b ≤ ∑ _b ∈ B_rem, ((1 / 2 : ℝ) * η * W_j) :=
          Finset.sum_le_sum fun b hb => le_of_lt (not_le.mp (Finset.mem_filter.mp hb).2)
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have hcard_le : (B_rem.card : ℝ) ≤ (B₀.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      have hsum_ge : η * (B₀.card : ℝ) * W_j ≤ ∑ b ∈ B₀, w b := by
        simpa only [hw_eq] using hstar_ge
      have hcomb : ((1 / 2 : ℝ) * η * (B₀.card : ℝ)) * W_j ≤ (B_dense.card : ℝ) * W_j := by
        linarith
      exact le_of_mul_le_mul_right hcomb hWj_pos
    -- Branch: either all b ∈ B_dense have bounded expansion (STOP), or one expands > p^(σ m) (SHRINK)
    by_cases hstop : ∀ b ∈ B_dense,
        (Fintype.card ↥(V.map (AddMonoidHom.mulLeft (b - b_star)) ⊔ H) : ℝ) ≤
          (p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card H : ℝ)
    · exact ⟨j, V, C_j, b_star, B_dense, hj_lt, hCj_sub, hCj_V, hCj_wt,
        hb_star, Finset.filter_subset _ _, hB_dense_card, hstop⟩
    · push Not at hstop
      obtain ⟨b_bad, hb_bad, hexpand⟩ := hstop
      let d : TruncRing (ZMod p) m := b_bad - b_star
      let V_next : AddSubgroup (TruncRing (ZMod p) m) := V ⊓ H.comap (AddMonoidHom.mulLeft d)
      let C_next : Finset (TruncRing (ZMod p) m) := C_j.filter (fun c => c * d ∈ H)
      have hC_next_sub : C_next ⊆ C_tilde :=
        Finset.Subset.trans (Finset.filter_subset _ _) hCj_sub
      have hC_next_V : ∀ c ∈ C_next, c ∈ V_next := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcj, hcd⟩
        refine ⟨hCj_V c hcj, ?_⟩
        change d * c ∈ H
        rwa [mul_comm]
      have hC_next_wt : ((1 / 2 : ℝ) * η) ^ (j + 1) * (∑ c ∈ C_tilde, ν_C c) ≤
          ∑ c ∈ C_next, ν_C c := by
        have hw_bad : (1 / 2 : ℝ) * η * W_j ≤ ∑ c ∈ C_next, ν_C c :=
          (Finset.mem_filter.mp hb_bad).2
        rw [pow_succ', mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left hCj_wt (by positivity)) hw_bad
      have hV_next_card : (Fintype.card V_next : ℝ) ≤
          (p : ℝ) ^ ((1 - ((j + 1 : ℕ) : ℝ) * σ) * (m : ℝ)) := by
        have hfib_nat := card_mul_eq_card_map_sup_mul_card_inf_comap V H d
        have hfib : (Fintype.card V : ℝ) * (Fintype.card H : ℝ) =
            (Fintype.card ↥(V.map (AddMonoidHom.mulLeft d) ⊔ H) : ℝ) * (Fintype.card V_next : ℝ) := by
          exact_mod_cast hfib_nat
        have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by
          have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
          exact Nat.cast_pos.mpr Fintype.card_pos
        have hV_next_pos : (0 : ℝ) < (Fintype.card V_next : ℝ) := by
          have : Nonempty V_next := ⟨⟨0, V_next.zero_mem⟩⟩
          exact Nat.cast_pos.mpr Fintype.card_pos
        have hstep1 : ((p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card V_next : ℝ)) * (Fintype.card H : ℝ) <
            (Fintype.card V : ℝ) * (Fintype.card H : ℝ) := by
          rw [hfib]
          have := mul_lt_mul_of_pos_right hexpand hV_next_pos
          linarith
        have hstep2 : (p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card V_next : ℝ) ≤
            (p : ℝ) ^ ((1 - (j : ℝ) * σ) * (m : ℝ)) :=
          le_trans (le_of_lt (lt_of_mul_lt_mul_right hstep1 (le_of_lt hH_pos))) hV_card
        have hrpow_split : (p : ℝ) ^ ((1 - (j : ℝ) * σ) * (m : ℝ)) =
            (p : ℝ) ^ (σ * (m : ℝ)) * (p : ℝ) ^ ((1 - ((j + 1 : ℕ) : ℝ) * σ) * (m : ℝ)) := by
          rw [← Real.rpow_add hp_pos]
          congr 1
          push_cast
          ring
        rw [hrpow_split] at hstep2
        exact le_of_mul_le_mul_left hstep2 (Real.rpow_pos_of_pos hp_pos _)
      exact ih (j + 1) (by omega) V_next C_next hC_next_sub hC_next_V hC_next_wt hV_next_card

/-- **Link 2 (`sigma_shrinking_greedy_intersection`)**:
Given a subgroup `H ≤ TruncRing (ZMod p) m`, a nonempty finset `B₀`, a weighted family
`(C_tilde, ν_C)` with pointwise pair lower bound
`p^(-2 τ₁ m) |B₀|^2 ≤ |{(b₁, b₂) ∈ B₀² : c * (b₁ - b₂) ∈ H}|`, and a shrinking exponent `σ > 0`,
iterated subgroup intersection terminates in `j < J := ⌊1 / σ⌋ + 1` steps, yielding a subgroup
`V`, a heavy subfamily `C_fin ⊆ C_tilde` contained in `V`, a base point `b_star ∈ B₀`, and a
dense subset `B_good ⊆ B₀` (`|B_good| ≥ (1/2) p^(-2 τ₁ m) |B₀|`) such that EVERY difference
`d = b - b_star` (`b ∈ B_good`) satisfies `|d · V ⊔ H| ≤ p^(σ m) |H|`. -/
theorem sigma_shrinking_greedy_intersection
    {p m : ℕ} [Fact p.Prime]
    (H : AddSubgroup (TruncRing (ZMod p) m))
    (B₀ : Finset (TruncRing (ZMod p) m)) (hB₀ : B₀.Nonempty)
    (C_tilde : Finset (TruncRing (ZMod p) m))
    (ν_C : TruncRing (ZMod p) m → ℝ)
    (hν_nonneg : ∀ c ∈ C_tilde, 0 ≤ ν_C c)
    (hν_pos : 0 < ∑ c ∈ C_tilde, ν_C c)
    (σ τ₁ : ℝ) (hσ_pos : 0 < σ)
    (hpair : ∀ c ∈ C_tilde,
      (p : ℝ) ^ (-2 * τ₁ * (m : ℝ)) * (B₀.card : ℝ) ^ 2 ≤
        (((B₀ ×ˢ B₀).filter (fun q => c * (q.1 - q.2) ∈ H)).card : ℝ)) :
    let J : ℕ := Nat.floor (1 / σ) + 1
    ∃ (j : ℕ) (V : AddSubgroup (TruncRing (ZMod p) m))
      (C_fin : Finset (TruncRing (ZMod p) m))
      (b_star : TruncRing (ZMod p) m)
      (B_good : Finset (TruncRing (ZMod p) m)),
      j < J ∧
      C_fin ⊆ C_tilde ∧
      (∀ c ∈ C_fin, c ∈ V) ∧
      ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ₁ * (m : ℝ))) ^ j * (∑ c ∈ C_tilde, ν_C c) ≤
        ∑ c ∈ C_fin, ν_C c ∧
      b_star ∈ B₀ ∧
      B_good ⊆ B₀ ∧
      (1 / 2 : ℝ) * (p : ℝ) ^ (-2 * τ₁ * (m : ℝ)) * (B₀.card : ℝ) ≤ (B_good.card : ℝ) ∧
      (∀ b ∈ B_good,
        (Fintype.card ↥(V.map (AddMonoidHom.mulLeft (b - b_star)) ⊔ H) : ℝ) ≤
          (p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card H : ℝ)) := by
  by_cases hm : m = 0
  · subst hm
    obtain ⟨b_star, hb_star⟩ := hB₀
    refine ⟨0, ⊤, C_tilde, b_star, B₀, Nat.succ_pos _, Finset.Subset.rfl,
      fun _ _ => trivial, by simp, hb_star, Finset.Subset.rfl, ?_, ?_⟩
    · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      linarith [show (0 : ℝ) ≤ (B₀.card : ℝ) from Nat.cast_nonneg _]
    · intro b _
      simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
      have hle : Fintype.card ↥((⊤ : AddSubgroup (TruncRing (ZMod p) 0)).map
          (AddMonoidHom.mulLeft (b - b_star)) ⊔ H) ≤ Fintype.card (TruncRing (ZMod p) 0) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hcard0 : Fintype.card (TruncRing (ZMod p) 0) = 1 := by
        rw [TruncRing.card_truncRing, pow_zero]
      have hH_ge : 1 ≤ Fintype.card H := by
        have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
        exact Fintype.card_pos
      exact_mod_cast le_trans hle (by omega)
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have htop_card : (Fintype.card (↥(⊤ : AddSubgroup (TruncRing (ZMod p) m))) : ℝ) ≤
        (p : ℝ) ^ ((1 - (0 : ℕ) * σ) * (m : ℝ)) := by
      have h1 : Fintype.card (↥(⊤ : AddSubgroup (TruncRing (ZMod p) m))) = p ^ m := by
        calc Fintype.card (↥(⊤ : AddSubgroup (TruncRing (ZMod p) m)))
            = Fintype.card (TruncRing (ZMod p) m) :=
              Fintype.card_congr
                { toFun := Subtype.val
                  invFun := fun x => ⟨x, trivial⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
          _ = (Fintype.card (ZMod p)) ^ m := TruncRing.card_truncRing
          _ = p ^ m := by rw [ZMod.card p]
      rw [h1]
      simp only [Nat.cast_zero, zero_mul, sub_zero, one_mul, Real.rpow_natCast, Nat.cast_pow, le_refl]
    exact sigma_shrinking_aux hm_pos H B₀ hB₀ C_tilde ν_C hν_nonneg hν_pos σ τ₁ hσ_pos hpair
      (Nat.floor (1 / σ) + 1) 0 (by omega) ⊤ C_tilde Finset.Subset.rfl
      (fun _ _ => trivial) (by simp) htop_card

end SigmaShrinking

/-!
## Part 3: Link 3 — Ultrametric Valuation-Frostman & Echelon Spillover over `TruncRing (ZMod p) m`
-/

section ValuationEchelon

/-- Valuation index set of an additive subgroup `W ≤ TruncRing F m`:
`valSet W = {valIndex w | w ∈ W, w ≠ 0}`. -/
noncomputable def valSet {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] {m : ℕ}
    (W : AddSubgroup (TruncRing F m)) : Finset ℕ :=
  (Finset.univ.filter (fun w : TruncRing F m => w ∈ W ∧ w ≠ 0)).image TruncRing.valIndex

/-- Pairwise difference valuation set of a finset `D ⊆ TruncRing F m`:
`diffValSet D = {valIndex (d₁ - d₂) | d₁, d₂ ∈ D, d₁ ≠ d₂}`. -/
def diffValSet {F : Type*} [AddCommGroup F] [DecidableEq F] {m : ℕ}
    (D : Finset (TruncRing F m)) : Finset ℕ :=
  ((D ×ˢ D).filter (fun q => q.1 ≠ q.2)).image (fun q => TruncRing.valIndex (q.1 - q.2))

theorem mem_valSet {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] {m : ℕ}
    (W : AddSubgroup (TruncRing F m)) (k : ℕ) :
    k ∈ valSet W ↔ ∃ w ∈ W, w ≠ 0 ∧ TruncRing.valIndex w = k := by
  simp only [valSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨hw, hne⟩, rfl⟩; exact ⟨w, hw, hne, rfl⟩
  · rintro ⟨w, hw, hne, rfl⟩; exact ⟨w, ⟨hw, hne⟩, rfl⟩

theorem valSet_lt_m {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] {m : ℕ}
    (W : AddSubgroup (TruncRing F m)) {k : ℕ} (hk : k ∈ valSet W) : k < m := by
  rcases (mem_valSet W k).mp hk with ⟨w, _, hne, rfl⟩
  exact (TruncRing.valIndex_lt_iff_ne_zero w).mpr hne

theorem valSet_mono {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] {m : ℕ}
    {W₁ W₂ : AddSubgroup (TruncRing F m)} (hle : W₁ ≤ W₂) :
    valSet W₁ ⊆ valSet W₂ := by
  intro k hk
  rcases (mem_valSet W₁ k).mp hk with ⟨w, hw, hne, rfl⟩
  exact (mem_valSet W₂ _).mpr ⟨w, hle hw, hne, rfl⟩

theorem mem_diffValSet {F : Type*} [AddCommGroup F] [DecidableEq F] {m : ℕ}
    (D : Finset (TruncRing F m)) (k : ℕ) :
    k ∈ diffValSet D ↔ ∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ TruncRing.valIndex (d₁ - d₂) = k := by
  simp only [diffValSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨d₁, d₂⟩, ⟨⟨hd₁, hd₂⟩, hne⟩, rfl⟩; exact ⟨d₁, hd₁, d₂, hd₂, hne, rfl⟩
  · rintro ⟨d₁, hd₁, d₂, hd₂, hne, rfl⟩; exact ⟨(d₁, d₂), ⟨⟨hd₁, hd₂⟩, hne⟩, rfl⟩

private def filtSubgroup {p m : ℕ} (W : AddSubgroup (TruncRing (ZMod p) m)) (k : ℕ) :
    AddSubgroup (TruncRing (ZMod p) m) where
  carrier := {w | w ∈ W ∧ ∀ j : Fin m, j.1 < k → w.coeff j = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
    refine ⟨W.add_mem hx hy, fun j hj => ?_⟩
    simp [hx0 j hj, hy0 j hj]
  neg_mem' := by
    rintro x ⟨hx, hx0⟩
    refine ⟨W.neg_mem hx, fun j hj => ?_⟩
    simp [hx0 j hj]

private lemma zmod_addSubgroup_card_of_ne_zero {p : ℕ} [Fact p.Prime]
    (S : AddSubgroup (ZMod p)) [Fintype S] (h : ∃ a ∈ S, a ≠ 0) :
    Fintype.card S = p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  obtain ⟨a, ha, hane⟩ := h
  have htop : ∀ b : ZMod p, b ∈ S := by
    intro b
    let c : ZMod p := b * a⁻¹
    have hc : c.val • a = b := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ hane, mul_one]
    rw [← hc]
    exact S.nsmul_mem ha c.val
  have heq : Fintype.card S = Fintype.card (ZMod p) :=
    Fintype.card_congr
      { toFun := Subtype.val
        invFun := fun b => ⟨b, htop b⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, ZMod.card p]

private lemma zmod_addSubgroup_card_of_all_zero {p : ℕ} [Fact p.Prime]
    (S : AddSubgroup (ZMod p)) [Fintype S] (h : ∀ a ∈ S, a = 0) :
    Fintype.card S = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨0, S.zero_mem⟩, fun ⟨a, ha⟩ => Subtype.ext (h a ha)⟩

private lemma filtSubgroup_step_card {p m : ℕ} [Fact p.Prime]
    (W : AddSubgroup (TruncRing (ZMod p) m)) (k : ℕ) (hk : k < m) :
    Fintype.card (filtSubgroup W k) =
      (if k ∈ valSet W then p else 1) * Fintype.card (filtSubgroup W (k + 1)) := by
  let evalK : filtSubgroup W k →+ ZMod p :=
    { toFun := fun w => w.1.coeff ⟨k, hk⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : filtSubgroup W k →+ evalK.range := evalK.rangeRestrict
  have hsurj : Function.Surjective φ := evalK.rangeRestrict_surjective
  have hker_equiv : φ.ker ≃ filtSubgroup W (k + 1) :=
    { toFun := fun w => ⟨w.1.1, w.1.2.1, fun j hj => by
        by_cases hjk : j.1 < k
        · exact w.1.2.2 j hjk
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext (show j.1 = k by omega)
          subst hjeq
          exact congrArg Subtype.val (AddMonoidHom.mem_ker.mp w.2)⟩
      invFun := fun w => ⟨⟨w.1, w.2.1, fun j hj => w.2.2 j (Nat.lt_succ_of_lt hj)⟩, by
        rw [AddMonoidHom.mem_ker]
        exact Subtype.ext (w.2.2 ⟨k, hk⟩ (Nat.lt_succ_self k))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := card_eq_card_mul_card_of_surjective_ker_equiv φ hsurj hker_equiv
  have hrange_iff : (∃ a ∈ evalK.range, a ≠ 0) ↔ k ∈ valSet W := by
    constructor
    · rintro ⟨a, ⟨⟨w, hwW, hw0⟩, rfl⟩, hane⟩
      have hval : TruncRing.valIndex w = k := (TruncRing.valIndex_eq_iff hk).mpr ⟨hw0, hane⟩
      have hwne : w ≠ 0 := (TruncRing.valIndex_lt_iff_ne_zero w).mp (hval ▸ hk)
      exact (mem_valSet W k).mpr ⟨w, hwW, hwne, hval⟩
    · intro hkW
      rcases (mem_valSet W k).mp hkW with ⟨w, hwW, _, hval⟩
      obtain ⟨hw0, hne⟩ := (TruncRing.valIndex_eq_iff hk).mp hval
      exact ⟨w.coeff ⟨k, hk⟩, ⟨⟨w, hwW, hw0⟩, rfl⟩, hne⟩
  rw [hcard]
  congr 1
  split_ifs with hkW
  · exact zmod_addSubgroup_card_of_ne_zero evalK.range (hrange_iff.mpr hkW)
  · apply zmod_addSubgroup_card_of_all_zero evalK.range
    intro a ha
    by_contra hane
    exact hkW (hrange_iff.mp ⟨a, ha, hane⟩)

/-- **Link 3 Theorem 1 (`valuation_filtration_card`)**:
For any additive subgroup `W ≤ TruncRing (ZMod p) m` (`p` prime),
`|W| = p ^ |valSet W|`. -/
theorem valuation_filtration_card {p m : ℕ} [Fact p.Prime]
    (W : AddSubgroup (TruncRing (ZMod p) m)) :
    Fintype.card W = p ^ (valSet W).card := by
  have hrec : ∀ d k : ℕ, k + d = m →
      Fintype.card (filtSubgroup W k) = p ^ ((valSet W).filter (fun x => k ≤ x)).card := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hkm : k = m := by omega
      subst k
      have hcard1 : Fintype.card (filtSubgroup W m) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨0, W.zero_mem, fun _ _ => rfl⟩, fun ⟨w, _, hw0⟩ => ?_⟩
        apply Subtype.ext
        ext j
        exact hw0 j j.2
      have hemp : (valSet W).filter (fun x => m ≤ x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        exact not_le.mpr (valSet_lt_m W hx)
      rw [hcard1, hemp, Finset.card_empty, pow_zero]
    | succ d ih =>
      intro k hk
      have hkm : k < m := by omega
      rw [filtSubgroup_step_card W k hkm, ih (k + 1) (by omega)]
      by_cases hkW : k ∈ valSet W
      · simp only [hkW, ↓reduceIte]
        have hins : (valSet W).filter (fun x => k ≤ x) =
            insert k ((valSet W).filter (fun x => k + 1 ≤ x)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hxW, hkx⟩
            by_cases hxeq : x = k
            · exact Or.inl hxeq
            · exact Or.inr ⟨hxW, by omega⟩
          · rintro (hxeq | ⟨hxW, hkx⟩)
            · rw [hxeq]; exact ⟨hkW, le_rfl⟩
            · exact ⟨hxW, by omega⟩
        have hnotmem : k ∉ (valSet W).filter (fun x => k + 1 ≤ x) := by
          simp
        rw [hins, Finset.card_insert_of_notMem hnotmem, pow_succ']
      · simp only [hkW, ↓reduceIte, one_mul]
        congr 2
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxW, hkx⟩
          exact ⟨hxW, by omega⟩
        · rintro ⟨hxW, hkx⟩
          exact ⟨hxW, by
            by_contra hlt
            have hxeq : x = k := by omega
            exact hkW (hxeq ▸ hxW)⟩
  have h0 := hrec m 0 (zero_add m)
  have heqW : Fintype.card (filtSubgroup W 0) = Fintype.card W :=
    Fintype.card_congr
      { toFun := fun w => ⟨w.1, w.2.1⟩
        invFun := fun w => ⟨w.1, w.2, fun j hj => (Nat.not_lt_zero j.1 hj).elim⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hfilt0 : (valSet W).filter (fun x => 0 ≤ x) = valSet W := by
    ext x; simp
  rw [heqW, hfilt0] at h0
  exact h0

/-- **Link 3 Theorem 2 (`valuation_filtration_proj_card`)**:
For any additive subgroup `W ≤ TruncRing (ZMod p) m` (`p` prime) and prefix level `r ≤ m`,
`|π_r(W)| = p ^ |valSet W ∩ [0, r)|`. -/
theorem valuation_filtration_proj_card {p m : ℕ} [Fact p.Prime]
    (W : AddSubgroup (TruncRing (ZMod p) m)) (r : ℕ) (hr : r ≤ m) :
    ((Finset.univ.filter (fun w : TruncRing (ZMod p) m => w ∈ W)).image
      (TruncRing.truncProj r hr)).card = p ^ ((valSet W).filter (· < r)).card := by
  let W_r : AddSubgroup (TruncRing (ZMod p) r) := W.map (TruncRing.truncProj r hr).toAddMonoidHom
  have hcard_img :
      ((Finset.univ.filter (fun w : TruncRing (ZMod p) m => w ∈ W)).image
        (TruncRing.truncProj r hr)).card = Fintype.card W_r := by
    have hset : (Finset.univ.filter (fun w : TruncRing (ZMod p) m => w ∈ W)).image
        (TruncRing.truncProj r hr) = (W_r : Set (TruncRing (ZMod p) r)).toFinset := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        SetLike.mem_coe, W_r, AddSubgroup.mem_map, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass]
    rw [hset, Set.toFinset_card]
    exact Fintype.card_congr (Equiv.refl _)
  have hval_eq : valSet W_r = (valSet W).filter (· < r) := by
    ext k
    simp only [Finset.mem_filter, mem_valSet]
    constructor
    · rintro ⟨y, hyWr, hyne, rfl⟩
      rcases hyWr with ⟨w, hwW, rfl⟩
      have hw_lt : TruncRing.valIndex w < r := by
        by_contra hge
        exact hyne ((TruncRing.truncProj_eq_zero_iff_valIndex_ge hr w).mpr (not_lt.mp hge))
      have hwne : w ≠ 0 := (TruncRing.valIndex_lt_iff_ne_zero w).mp (lt_of_lt_of_le hw_lt hr)
      have hvi := TruncRing.valIndex_truncProj hr hw_lt
      exact ⟨⟨w, hwW, hwne, hvi.symm⟩, hvi ▸ hw_lt⟩
    · rintro ⟨⟨w, hwW, _, rfl⟩, hkr⟩
      have hyne : TruncRing.truncProj r hr w ≠ 0 := by
        intro h0
        have := (TruncRing.truncProj_eq_zero_iff_valIndex_ge hr w).mp h0
        omega
      exact ⟨TruncRing.truncProj r hr w, ⟨w, hwW, rfl⟩, hyne, TruncRing.valIndex_truncProj hr hkr⟩
  rw [hcard_img, valuation_filtration_card W_r, hval_eq]

/-- **Link 3 Theorem 3 (`tree_branching_valuation_lb`)**:
For any finset `D ⊆ TruncRing (ZMod p) m` and any prefix level `r ≤ m`,
`|π_r(D)| ≤ p ^ |diffValSet D ∩ [0, r)|`. -/
theorem tree_branching_valuation_lb {p m : ℕ} [Fact p.Prime]
    (D : Finset (TruncRing (ZMod p) m)) (r : ℕ) (hr : r ≤ m) :
    (D.image (TruncRing.truncProj r hr)).card ≤ p ^ ((diffValSet D).filter (· < r)).card := by
  induction r with
  | zero =>
    have hle : (D.image (TruncRing.truncProj 0 hr)).card ≤ Fintype.card (TruncRing (ZMod p) 0) :=
      Finset.card_le_univ _
    have hcard0 : Fintype.card (TruncRing (ZMod p) 0) = 1 := by
      rw [TruncRing.card_truncRing, pow_zero]
    have hemp : (diffValSet D).filter (· < 0) = ∅ := by simp
    rw [hemp, Finset.card_empty, pow_zero]
    omega
  | succ r ih =>
    have hr_le : r ≤ m := Nat.le_of_succ_le hr
    let S₁ : Finset (TruncRing (ZMod p) (r + 1)) := D.image (TruncRing.truncProj (r + 1) hr)
    let S₀ : Finset (TruncRing (ZMod p) r) := D.image (TruncRing.truncProj r hr_le)
    let π : TruncRing (ZMod p) (r + 1) → TruncRing (ZMod p) r :=
      TruncRing.truncProj r (Nat.le_succ r)
    have hpart : S₁.card = ∑ w ∈ S₀, (S₁.filter (fun z => π z = w)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      have h1 : ∀ z ∈ S₁, (∑ w ∈ S₀, if π z = w then 1 else 0) = 1 := by
        intro z hz
        rw [Finset.sum_ite_eq]
        have hmem : π z ∈ S₀ := by
          rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
          exact Finset.mem_image.mpr ⟨d, hd, TruncRing.truncProj_comp (Nat.le_succ r) hr d⟩
        simp [hmem]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    by_cases hrD : r ∈ diffValSet D
    · have hfib : ∀ w ∈ S₀, (S₁.filter (fun z => π z = w)).card ≤ p := by
        intro w _
        have hinj : Function.Injective (fun z : {z // z ∈ S₁.filter (fun z => π z = w)} =>
            z.1.coeff ⟨r, Nat.lt_succ_self r⟩) := by
          rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hcoeff
          apply Subtype.ext
          ext i
          by_cases hir : i.1 < r
          · have h1 := congrArg (fun u : TruncRing (ZMod p) r => u.coeff ⟨i.1, hir⟩)
              (Finset.mem_filter.mp hz₁).2
            have h2 := congrArg (fun u : TruncRing (ZMod p) r => u.coeff ⟨i.1, hir⟩)
              (Finset.mem_filter.mp hz₂).2
            simp only [π, TruncRing.truncProj_coeff] at h1 h2
            exact h1.trans h2.symm
          · have hieq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (show i.1 = r by omega)
            rw [hieq]
            exact hcoeff
        calc (S₁.filter (fun z => π z = w)).card
            = Fintype.card {z // z ∈ S₁.filter (fun z => π z = w)} := (Fintype.card_coe _).symm
          _ ≤ Fintype.card (ZMod p) := Fintype.card_le_of_injective _ hinj
          _ = p := ZMod.card p
      have hcard_le : S₁.card ≤ S₀.card * p := by
        rw [hpart]
        calc ∑ w ∈ S₀, (S₁.filter (fun z => π z = w)).card
            ≤ ∑ _w ∈ S₀, p := Finset.sum_le_sum hfib
          _ = S₀.card * p := by rw [Finset.sum_const, smul_eq_mul]
      have hins : (diffValSet D).filter (· < r + 1) =
          insert r ((diffValSet D).filter (· < r)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxD, hxr⟩
          by_cases hxeq : x = r
          · exact Or.inl hxeq
          · exact Or.inr ⟨hxD, by omega⟩
        · rintro (hxeq | ⟨hxD, hxr⟩)
          · rw [hxeq]; exact ⟨hrD, Nat.lt_succ_self r⟩
          · exact ⟨hxD, Nat.lt_succ_of_lt hxr⟩
      have hnotmem : r ∉ (diffValSet D).filter (· < r) := by simp
      rw [hins, Finset.card_insert_of_notMem hnotmem, pow_succ]
      exact le_trans hcard_le (Nat.mul_le_mul_right p (ih hr_le))
    · have hfib : ∀ w ∈ S₀, (S₁.filter (fun z => π z = w)).card ≤ 1 := by
        intro w _
        rw [Finset.card_le_one]
        intro z₁ hz₁ z₂ hz₂
        rcases Finset.mem_filter.mp hz₁ with ⟨hz₁S, hπ₁⟩
        rcases Finset.mem_filter.mp hz₂ with ⟨hz₂S, hπ₂⟩
        rcases Finset.mem_image.mp hz₁S with ⟨d₁, hd₁, rfl⟩
        rcases Finset.mem_image.mp hz₂S with ⟨d₂, hd₂, rfl⟩
        by_contra hne
        have hd_ne : d₁ ≠ d₂ := fun h => hne (congrArg _ h)
        have hproj_r : TruncRing.truncProj r hr_le d₁ = TruncRing.truncProj r hr_le d₂ := by
          rw [← TruncRing.truncProj_comp (Nat.le_succ r) hr d₁,
              ← TruncRing.truncProj_comp (Nat.le_succ r) hr d₂]
          exact hπ₁.trans hπ₂.symm
        have hzero : ∀ j : Fin m, j.1 < r → (d₁ - d₂).coeff j = 0 := by
          intro j hj
          have h := congrArg (fun u : TruncRing (ZMod p) r => u.coeff ⟨j.1, hj⟩) hproj_r
          simp only [TruncRing.truncProj_coeff] at h
          simp only [TruncRing.sub_coeff, sub_eq_zero]
          exact h
        have hr_ne : (d₁ - d₂).coeff ⟨r, hr⟩ ≠ 0 := by
          intro h0
          apply hne
          ext i
          simp only [TruncRing.truncProj_coeff]
          by_cases hir : i.1 < r
          · have h := congrArg (fun u : TruncRing (ZMod p) r => u.coeff ⟨i.1, hir⟩) hproj_r
            simpa only [TruncRing.truncProj_coeff] using h
          · have hieq : i.1 = r := by omega
            have hfin : (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin m) = ⟨r, hr⟩ := Fin.ext hieq
            rw [hfin]
            exact sub_eq_zero.mp h0
        have hval : TruncRing.valIndex (d₁ - d₂) = r :=
          (TruncRing.valIndex_eq_iff hr).mpr ⟨hzero, hr_ne⟩
        exact hrD ((mem_diffValSet D r).mpr ⟨d₁, hd₁, d₂, hd₂, hd_ne, hval⟩)
      have hcard_le : S₁.card ≤ S₀.card := by
        rw [hpart]
        calc ∑ w ∈ S₀, (S₁.filter (fun z => π z = w)).card
            ≤ ∑ _w ∈ S₀, 1 := Finset.sum_le_sum hfib
          _ = S₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt_eq : (diffValSet D).filter (· < r + 1) = (diffValSet D).filter (· < r) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxD, hxr⟩
          refine ⟨hxD, ?_⟩
          by_contra hge
          have hxeq : x = r := by omega
          exact hrD (hxeq ▸ hxD)
        · rintro ⟨hxD, hxr⟩
          exact ⟨hxD, Nat.lt_succ_of_lt hxr⟩
      rw [hfilt_eq]
      exact le_trans hcard_le (ih hr_le)

/-- **Link 3 Theorem 4 (`echelon_spillover_bound`)**:
If `H, V ≤ TruncRing (ZMod p) m` and `D ⊆ TruncRing (ZMod p) m` satisfies
`|d · V ⊔ H| ≤ p^(σ m) |H|` for all `d ∈ D`, then for every pairwise difference valuation
`k ∈ diffValSet D`, the spillover of `k + valSet V` (truncated below `m`) outside `valSet H`
has cardinality at most `2 σ m`. -/
theorem echelon_spillover_bound
    {p m : ℕ} [Fact p.Prime]
    (H V : AddSubgroup (TruncRing (ZMod p) m))
    (D : Finset (TruncRing (ZMod p) m))
    (σ : ℝ)
    (hD : ∀ d ∈ D,
      (Fintype.card ↥(V.map (AddMonoidHom.mulLeft d) ⊔ H) : ℝ) ≤
        (p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card H : ℝ)) :
    ∀ k ∈ diffValSet D,
      (((((valSet V).image (k + ·)).filter (· < m)) \ valSet H).card : ℝ) ≤
        2 * σ * (m : ℝ) := by
  intro k hk
  rcases (mem_diffValSet D k).mp hk with ⟨d₁, hd₁, d₂, hd₂, _, hval_k⟩
  let d_k : TruncRing (ZMod p) m := d₁ - d₂
  let W : AddSubgroup (TruncRing (ZMod p) m) := V.map (AddMonoidHom.mulLeft d_k) ⊔ H
  let W₁ : AddSubgroup (TruncRing (ZMod p) m) := V.map (AddMonoidHom.mulLeft d₁) ⊔ H
  let W₂ : AddSubgroup (TruncRing (ZMod p) m) := V.map (AddMonoidHom.mulLeft d₂) ⊔ H
  -- Step 1: W ≤ W₁ ⊔ W₂
  have hW_le : W ≤ W₁ ⊔ W₂ := by
    refine sup_le ?_ (le_trans (le_sup_right (a := V.map (AddMonoidHom.mulLeft d₁)) (b := H))
      (le_sup_left (a := W₁) (b := W₂)))
    rintro x ⟨v, hv, rfl⟩
    have hsub : AddMonoidHom.mulLeft d_k v = d₁ * v + -(d₂ * v) := by
      change (d₁ - d₂) * v = d₁ * v + -(d₂ * v); ring
    rw [hsub]
    have h1 : d₁ * v ∈ W₁ :=
      le_sup_left (a := V.map (AddMonoidHom.mulLeft d₁)) (b := H) ⟨v, hv, rfl⟩
    have h2 : d₂ * v ∈ W₂ :=
      le_sup_left (a := V.map (AddMonoidHom.mulLeft d₂)) (b := H) ⟨v, hv, rfl⟩
    exact (W₁ ⊔ W₂).add_mem (le_sup_left (a := W₁) (b := W₂) h1)
      (le_sup_right (a := W₁) (b := W₂) (W₂.neg_mem h2))
  -- Step 2: |W| ≤ p^(2 σ m) * |H|
  have hH_le_inf : H ≤ W₁ ⊓ W₂ :=
    le_inf (le_sup_right (a := V.map (AddMonoidHom.mulLeft d₁)) (b := H))
      (le_sup_right (a := V.map (AddMonoidHom.mulLeft d₂)) (b := H))
  have hcard_W_le_sup : Fintype.card W ≤ Fintype.card ↥(W₁ ⊔ W₂) :=
    Fintype.card_le_of_injective (fun x : W => (⟨x.1, hW_le x.2⟩ : ↥(W₁ ⊔ W₂)))
      (fun _ _ h => Subtype.ext (by injection h))
  have hcard_H_le_inf : Fintype.card H ≤ Fintype.card ↥(W₁ ⊓ W₂) :=
    Fintype.card_le_of_injective (fun x : H => (⟨x.1, hH_le_inf x.2⟩ : ↥(W₁ ⊓ W₂)))
      (fun _ _ h => Subtype.ext (by injection h))
  have hcard_prod_nat : Fintype.card W * Fintype.card H ≤ Fintype.card W₁ * Fintype.card W₂ := by
    rw [card_mul_eq_card_sup_mul_card_inf W₁ W₂]
    exact Nat.mul_le_mul hcard_W_le_sup hcard_H_le_inf
  have hcard_prod : (Fintype.card W : ℝ) * (Fintype.card H : ℝ) ≤
      (Fintype.card W₁ : ℝ) * (Fintype.card W₂ : ℝ) := by exact_mod_cast hcard_prod_nat
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by
    have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hW_card_le : (Fintype.card W : ℝ) ≤ (p : ℝ) ^ (2 * σ * (m : ℝ)) * (Fintype.card H : ℝ) := by
    have hmul : (Fintype.card W₁ : ℝ) * (Fintype.card W₂ : ℝ) ≤
        ((p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card H : ℝ)) *
          ((p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card H : ℝ)) :=
      mul_le_mul (hD d₁ hd₁) (hD d₂ hd₂) (Nat.cast_nonneg _) (by positivity)
    have hcomb : (Fintype.card W : ℝ) * (Fintype.card H : ℝ) ≤
        ((p : ℝ) ^ (2 * σ * (m : ℝ)) * (Fintype.card H : ℝ)) * (Fintype.card H : ℝ) := by
      calc (Fintype.card W : ℝ) * (Fintype.card H : ℝ)
          ≤ (Fintype.card W₁ : ℝ) * (Fintype.card W₂ : ℝ) := hcard_prod
        _ ≤ ((p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card H : ℝ)) *
              ((p : ℝ) ^ (σ * (m : ℝ)) * (Fintype.card H : ℝ)) := hmul
        _ = ((p : ℝ) ^ (σ * (m : ℝ)) * (p : ℝ) ^ (σ * (m : ℝ))) *
              (Fintype.card H : ℝ) * (Fintype.card H : ℝ) := by ring
        _ = ((p : ℝ) ^ (2 * σ * (m : ℝ)) * (Fintype.card H : ℝ)) * (Fintype.card H : ℝ) := by
              rw [← Real.rpow_add hp_pos]
              have hexp : σ * (m : ℝ) + σ * (m : ℝ) = 2 * σ * (m : ℝ) := by ring
              rw [hexp]
    exact le_of_mul_le_mul_right hcomb hH_pos
  -- Step 3: S := ((valSet V).image (k + ·)).filter (· < m) ⊆ valSet W and valSet H ⊆ valSet W
  let S : Finset ℕ := ((valSet V).image (k + ·)).filter (· < m)
  have hH_sub_W : valSet H ⊆ valSet W :=
    valSet_mono (le_sup_right (a := V.map (AddMonoidHom.mulLeft d_k)) (b := H))
  have hS_sub_W : S ⊆ valSet W := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_img, hsm⟩
    rcases Finset.mem_image.mp hs_img with ⟨r, hrV, rfl⟩
    rcases (mem_valSet V r).mp hrV with ⟨v, hvV, _, hval_v⟩
    have hsum_lt : TruncRing.valIndex d_k + TruncRing.valIndex v < m := by
      rw [hval_k, hval_v]; exact hsm
    have hmul_val : TruncRing.valIndex (d_k * v) = k + r := by
      rw [TruncRing.valIndex_mul hsum_lt, hval_k, hval_v]
    have hmul_ne : d_k * v ≠ 0 :=
      (TruncRing.valIndex_lt_iff_ne_zero (d_k * v)).mp (hmul_val ▸ hsm)
    have hmul_mem : d_k * v ∈ W :=
      le_sup_left (a := V.map (AddMonoidHom.mulLeft d_k)) (b := H) ⟨v, hvV, rfl⟩
    exact (mem_valSet W (k + r)).mpr ⟨d_k * v, hmul_mem, hmul_ne, hmul_val⟩
  have hdisj : Disjoint (valSet H) (S \ valSet H) := Finset.disjoint_sdiff
  have hunion_sub : valSet H ∪ (S \ valSet H) ⊆ valSet W :=
    Finset.union_subset hH_sub_W (Finset.Subset.trans Finset.sdiff_subset hS_sub_W)
  have hcard_add : (valSet H).card + (S \ valSet H).card ≤ (valSet W).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion_sub
  -- Step 4: Convert via valuation_filtration_card and take rpow monotonicity
  have hpow_nat : Fintype.card H * p ^ (S \ valSet H).card ≤ Fintype.card W := by
    rw [valuation_filtration_card H, valuation_filtration_card W, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hcard_add
  have hpow_r : (Fintype.card H : ℝ) * (p : ℝ) ^ (S \ valSet H).card ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast hpow_nat
  have hpow_le : (p : ℝ) ^ ((S \ valSet H).card : ℝ) ≤ (p : ℝ) ^ (2 * σ * (m : ℝ)) := by
    rw [Real.rpow_natCast]
    have h1 : (p : ℝ) ^ (S \ valSet H).card * (Fintype.card H : ℝ) ≤
        (p : ℝ) ^ (2 * σ * (m : ℝ)) * (Fintype.card H : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right h1 hH_pos
  exact (Real.rpow_le_rpow_left_iff hp_gt_one).mp hpow_le

end ValuationEchelon

end CharpKneserGMT.GreedyAndValuationEchelon
