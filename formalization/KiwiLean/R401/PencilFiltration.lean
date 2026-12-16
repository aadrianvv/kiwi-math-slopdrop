module

public import KiwiLean.R401.PencilTaylor
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# R401 §4: filtration dimension accounting

An earlier Taylor-order subspace is killed by the current multiplier.
Rank–nullity applied to each successive sum says that the dimension of
the accumulated image pays for every new surviving graded piece.
This file uses a fixed source subspace (the graded piece in the
manuscript) and records precisely where section coverage is needed.
-/

namespace KiwiLean.R401.PencilFiltration

open scoped PowerSeries BigOperators
open PencilTaylor Finset

section LinearAlgebra

variable {K V T : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup T] [Module K T]

/-- Adding a new subspace pays for its whole image whenever the preceding
subspace is killed by the current map. -/
theorem finrank_map_add_le_finrank_sup_of_killed (F : V →ₗ[K] T) (E W : Submodule K V)
    (killed : E ≤ LinearMap.ker F) :
    Module.finrank K E + Module.finrank K (W.map F) ≤ Module.finrank K (E ⊔ W : Submodule K V) := by
  let L : Submodule K V := E ⊔ W
  let F' := F.domRestrict L
  have kernelInclusion : E ≤ F'.ker.map L.subtype := by
    intro x hx
    refine ⟨⟨x, (show E ≤ L from le_sup_left) hx⟩, ?_, rfl⟩
    exact killed hx
  have kernelBudget := Submodule.finrank_mono kernelInclusion
  rw [Submodule.finrank_map_subtype_eq] at kernelBudget
  have rangeInclusion : W.map F ≤ F'.range := by
    rw [show F' = F.domRestrict L from rfl, LinearMap.range_domRestrict]
    exact Submodule.map_mono le_sup_right
  have rangeBudget := Submodule.finrank_mono rangeInclusion
  have rankNullity := LinearMap.finrank_range_add_finrank_ker F'
  change _ ≤ Module.finrank K L
  omega

/-- Each new image gives independently charged dimension in the
accumulated subspace if the corresponding map kills earlier pieces. -/
theorem sum_finrank_map_le_finrank_prefix (S : ℕ → Submodule K V) (J : ℕ → V →ₗ[K] T)
    (killedEarlier : ∀ i j, j < i → S j ≤ (J i).ker) (n : ℕ) :
    (∑ k ∈ Finset.range n, Module.finrank K ((S k).map (J k))) ≤
      Module.finrank K ((Finset.range n).sup S : Submodule K V) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have killed : (Finset.range n).sup S ≤ (J n).ker := Finset.sup_le_iff.mpr fun j hj =>
      killedEarlier n j (Finset.mem_range.mp hj)
    have step := finrank_map_add_le_finrank_sup_of_killed (J n) ((Finset.range n).sup S) (S n) killed
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, sup_comm]
    exact (Nat.add_le_add_right ih _).trans step

end LinearAlgebra

section Algebra

variable (K : Type*) {A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The kernel of the base multiplication power in the fixed graded piece. -/
def baseKernel (R : Submodule K A) (P : A) (t : ℕ) : Submodule K A :=
  R ⊓ LinearMap.ker (LinearMap.mulLeft K (P ^ t))

/-- The coordinates of a section stay in the original graded piece. -/
def IsGradedKernelSection (R : Submodule K A) (P X : A) (t : ℕ) (u : PowerSeries A) : Prop :=
  pencil P X ^ t * u = 0 ∧ ∀ i, PowerSeries.coeff i u ∈ R

/-- The subspace at one Taylor order. -/
def orderSpan (R : Submodule K A) (P X : A) (t b : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ u : PowerSeries A,
    IsGradedKernelSection K R P X t u ∧ PowerSeries.coeff b u = x}

/-- The full span across all Taylor orders of all graded kernel sections. -/
def taylorSpan (R : Submodule K A) (P X : A) (t : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ (u : PowerSeries A) (b : ℕ),
    IsGradedKernelSection K R P X t u ∧ PowerSeries.coeff b u = x}

theorem orderSpan_le_taylorSpan (R : Submodule K A) (P X : A) (t b : ℕ) :
    orderSpan K R P X t b ≤ taylorSpan K R P X t := by
  apply Submodule.span_mono
  rintro x ⟨u, hu, rfl⟩
  exact ⟨u, b, hu, rfl⟩

theorem taylorSpan_le_source (R : Submodule K A) (P X : A) (t : ℕ) :
    taylorSpan K R P X t ≤ R := by
  apply Submodule.span_le.mpr
  rintro x ⟨u, b, hu, rfl⟩
  exact hu.2 b

/-- The image of the graded Taylor span after multiplication by `P^h`
has dimension at least the sum of all the indicated derivative pieces.
The previous order vanishes after the current multiplier; the current
order maps onto the corresponding `X^b R_t` piece upon dividing by a
nonzero signed binomial. This is the finite sum at manuscript lines
142–145, with section coverage and characteristic conditions explicit. -/
theorem filtered_piece_rank_sum_le [FiniteDimensional K A]
    (R : Submodule K A) (P X : A) {t h : ℕ} (i : ℕ)
    (positive : 0 < t) (within : t ≤ h)
    (coverage : ∀ w ∈ baseKernel K R P t, ∃ u : PowerSeries A,
      IsGradedKernelSection K R P X t u ∧ PowerSeries.coeff 0 u = w)
    (scalarGood : ∀ k < i+1, let b := h - t + 1 + k
      (-1 : K) ^ b * ((t - 1 + b).choose b : K) ≠ 0) :
    let Rt := (baseKernel K R P t).map (LinearMap.mulLeft K (P ^ (t - 1)))
    (∑ k ∈ Finset.range (i + 1),
      Module.finrank K (Rt.map (LinearMap.mulLeft K (X ^ (h - t + 1 + k))))) ≤
      Module.finrank K ((taylorSpan K R P X t).map (LinearMap.mulLeft K (P ^ h))) := by
  let Rt := (baseKernel K R P t).map (LinearMap.mulLeft K (P ^ (t - 1)))
  let b := fun k : ℕ => h - t + 1 + k
  let B := LinearMap.mulLeft K (P ^ h)
  let J := fun k : ℕ => LinearMap.mulLeft K (P ^ k)
  let S := fun k : ℕ => (orderSpan K R P X t (b k)).map B
  let target := (taylorSpan K R P X t).map B
  have killedEarlier (k j : ℕ) (earlier : j < k) : S j ≤ (J k).ker := by
    have seedKilled : orderSpan K R P X t (b j) ≤ (J k).ker.comap B := by
      apply Submodule.span_le.mpr
      rintro x ⟨u, hu, rfl⟩
      change P ^ k * (P ^ h * PowerSeries.coeff (b j) u) = 0
      have orderBefore : b j < b k := Nat.add_lt_add_left earlier _
      exact (filtered_pencil_coefficient P X u k positive within hu.1).2 (b j) orderBefore
    rintro y ⟨x,hx,rfl⟩
    exact seedKilled hx
  have ontoPiece (k : ℕ) (hk : k < i + 1) :
      Rt.map (LinearMap.mulLeft K (X ^ b k)) ≤ (S k).map (J k) := by
    let a : K := (-1 : K) ^ (b k) * ((t - 1 + b k).choose (b k) : K)
    have nonzero : a ≠ 0 := scalarGood k hk
    rintro y ⟨mid, midIn, rfl⟩
    obtain ⟨w, wIn, rfl⟩ := midIn
    obtain ⟨u, hu, u0⟩ := coverage w wIn
    let v := PowerSeries.coeff (b k) u
    have vIn : v ∈ orderSpan K R P X t (b k) := Submodule.subset_span ⟨u, hu, rfl⟩
    have imageIn : J k (B v) ∈ (S k).map (J k) :=
      Submodule.mem_map_of_mem ⟨v,vIn,rfl⟩
    have current : J k (B v) = a • (X ^ b k * (P ^ (t - 1) * w)) := by
      change P ^ k * (P ^ h * PowerSeries.coeff (b k) u) =
        a • (X ^ b k * (P ^ (t - 1) * w))
      have active := (filtered_pencil_coefficient P X u k positive within hu.1).1
      rw [u0] at active
      rw [active, Algebra.smul_def]
      simp only [a, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [current] at imageIn
    have unscaled := (S k).map (J k) |>.smul_mem a⁻¹ imageIn
    rw [smul_smul, inv_mul_cancel₀ nonzero, one_smul] at unscaled
    exact unscaled
  have sumLe : (∑ k ∈ Finset.range (i+1),
      Module.finrank K (Rt.map (LinearMap.mulLeft K (X ^ b k)))) ≤
      ∑ k ∈ Finset.range (i+1), Module.finrank K ((S k).map (J k)) :=
    Finset.sum_le_sum fun k hk => Submodule.finrank_mono (ontoPiece k (Finset.mem_range.mp hk))
  have prefixLe : (Finset.range (i+1)).sup S ≤ target := by
    apply Finset.sup_le_iff.mpr
    intro k _
    exact Submodule.map_mono (orderSpan_le_taylorSpan K R P X t (b k))
  exact sumLe.trans ((sum_finrank_map_le_finrank_prefix S J killedEarlier (i+1)).trans
    (Submodule.finrank_mono prefixLe))

end Algebra

end KiwiLean.R401.PencilFiltration
