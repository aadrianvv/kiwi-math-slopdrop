import KiwiLean.R189.IntrinsicProjection
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Exact Gram–Schmidt identities for the two geometric splices

The source says that lifting preceding basis vectors does not change
the later Gram–Schmidt lengths after deleting the normal direction.
The proofs use the actual orthogonality and membership characterization
of each Gram–Schmidt vector, not a coordinate convention or a bound.
Source: R189 PROOF.md:311.
-/

noncomputable section

open Set Module InnerProductSpace
open KiwiLean.R189.MatchedProjection KiwiLean.R189.IntrinsicProjection
open scoped InnerProductSpace

namespace KiwiLean.R189.PeelGramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Real span of all columns strictly before column i. -/
def prefixSpan {n : ℕ} (f : Fin n → E) (i : Fin n) : Submodule ℝ E :=
  Submodule.span ℝ (f '' Iio i)

theorem mem_prefixSpan {n : ℕ} (f : Fin n → E) {j i : Fin n} (before : j < i) :
    f j ∈ prefixSpan f i := Submodule.subset_span ⟨j, before, rfl⟩

/-- The difference between a vector and its Gram–Schmidt vector lies
in the span of the strictly earlier original vectors. -/
theorem sub_gramSchmidt_mem_prefix {n : ℕ} (f : Fin n → E) (i : Fin n) :
    f i - gramSchmidt ℝ f i ∈ prefixSpan f i := by
  rw [gramSchmidt_def, sub_sub_cancel]
  apply Submodule.sum_mem
  intro k hk
  have before : k < i := Finset.mem_Iio.mp hk
  have prev : gramSchmidt ℝ f k ∈ prefixSpan f i :=
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.mpr before))
      (gramSchmidt_mem_span ℝ f le_rfl)
  rw [Submodule.starProjection_singleton]
  exact Submodule.smul_mem _ _ prev

/-- A vector is the Gram–Schmidt residual if it is perpendicular to
all earlier vectors and differs from the current column by their span. -/
theorem gramSchmidt_eq_of_prefix {n : ℕ} (f : Fin n → E) (i : Fin n) (a : E)
    (difference : f i - a ∈ prefixSpan f i)
    (perpendicular : ∀ j < i, ⟪a, f j⟫_ℝ = 0) :
    gramSchmidt ℝ f i = a := by
  let d := gramSchmidt ℝ f i - a
  have inSpan : d ∈ prefixSpan f i := by
    have submem := Submodule.sub_mem (prefixSpan f i) difference (sub_gramSchmidt_mem_prefix f i)
    convert submem using 1
    unfold d
    abel
  have orth : prefixSpan f i ≤ (innerₗ E d).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪d, f j⟫_ℝ = 0
    unfold d
    rw [inner_sub_left, gramSchmidt_inv_triangular ℝ f hj, perpendicular j hj, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (LinearMap.mem_ker.mp (orth inSpan)))

/-- The genuine first step: after the head normal v, each
Gram–Schmidt vector is exactly the embedded Gram–Schmidt vector of
the actual transverse projections of the subsequent columns. -/
theorem gramSchmidt_succ_transverse {n : ℕ} (f : Fin (n + 1) → E)
    {v : E} (vNonzero : v ≠ 0) (head : f 0 = v)
    (g : Fin n → realNormalPlane v)
    (tail : ∀ j, transverseToPlane v vNonzero (f j.succ) = g j) (i : Fin n) :
    gramSchmidt ℝ f i.succ = ((gramSchmidt ℝ g i : realNormalPlane v) : E) := by
  let a := gramSchmidt ℝ g i
  have axis : v ∈ prefixSpan f i.succ :=
    head ▸ mem_prefixSpan f (show (0 : Fin (n + 1)) < i.succ by exact Fin.succ_pos i)
  have tailSpan :
      (prefixSpan g i).map (realNormalPlane v).subtype ≤ prefixSpan f i.succ := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change (g j : E) ∈ prefixSpan f i.succ
    rw [← tail j]
    change transverse v (f j.succ) ∈ prefixSpan f i.succ
    rw [transverse_apply]
    exact Submodule.sub_mem _ (mem_prefixSpan f (Fin.succ_lt_succ_iff.mpr hj))
      (Submodule.smul_mem _ _ axis)
  apply gramSchmidt_eq_of_prefix f i.succ (a : E)
  · have tailDifference : (g i : E) - (a : E) ∈ prefixSpan f i.succ :=
      tailSpan (Submodule.mem_map_of_mem (sub_gramSchmidt_mem_prefix g i))
    have normalDifference : f i.succ - (g i : E) ∈ prefixSpan f i.succ := by
      rw [← tail i]
      change f i.succ - transverse v (f i.succ) ∈ _
      rw [transverse_apply, sub_sub_cancel]
      exact Submodule.smul_mem _ _ axis
    have both := Submodule.add_mem _ normalDifference tailDifference
    convert both using 1
    abel
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro _
      rw [head, real_inner_comm]
      exact mem_normalPlane.mp a.2
    · intro before
      rw [← pair_transverse_right a.2 (f k.succ)]
      change ⟪(a : E), ((transverseToPlane v vNonzero (f k.succ) : realNormalPlane v) : E)⟫_ℝ = 0
      rw [tail k, ← Submodule.coe_inner]
      exact gramSchmidt_inv_triangular ℝ g (Fin.succ_lt_succ_iff.mp before)

/-- Appending a last column does not alter Gram–Schmidt vectors of
the earlier intrinsic columns. -/
theorem gramSchmidt_castSucc_embedded {n : ℕ} (f : Fin (n + 1) → E)
    (W : Submodule ℝ E) (g : Fin n → W) (early : ∀ j, f j.castSucc = (g j : E)) (i : Fin n) :
    gramSchmidt ℝ f i.castSucc = ((gramSchmidt ℝ g i : W) : E) := by
  let a := gramSchmidt ℝ g i
  have prefixMap : (prefixSpan g i).map W.subtype ≤ prefixSpan f i.castSucc := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change (g j : E) ∈ prefixSpan f i.castSucc
    rw [← early j]
    exact mem_prefixSpan f (show j.castSucc < i.castSucc from hj)
  apply gramSchmidt_eq_of_prefix f i.castSucc (a : E)
  · rw [early]
    exact prefixMap (Submodule.mem_map_of_mem (sub_gramSchmidt_mem_prefix g i))
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro impossible
      exact False.elim ((not_lt_of_ge (Fin.castSucc_lt_last i).le) impossible)
    · intro before
      rw [early, ← Submodule.coe_inner]
      exact gramSchmidt_inv_triangular ℝ g (show k < i from before)

/-- When the previous columns span the normal plane, the last vector
after Gram–Schmidt is exactly the reciprocal-normal vector coming
from the anchor's integral pairing one. -/
theorem gramSchmidt_last_normal {n : ℕ} (f : Fin (n + 1) → E)
    {w : E} (wNonzero : w ≠ 0) (g : Fin n → realNormalPlane w)
    (early : ∀ j, f j.castSucc = (g j : E))
    (fullSpan : Submodule.span ℝ (Set.range g) = ⊤)
    (pairing : ⟪w, f (Fin.last n)⟫_ℝ = 1) :
    gramSchmidt ℝ f (Fin.last n) = (‖w‖ ^ 2)⁻¹ • w := by
  let a := (‖w‖ ^ 2)⁻¹ • w
  have sqNonzero : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr wNonzero)
  have fullPrefix :
      (⊤ : Submodule ℝ (realNormalPlane w)).map (realNormalPlane w).subtype ≤ prefixSpan f (Fin.last n) := by
    rw [← fullSpan, Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change (g j : E) ∈ prefixSpan f (Fin.last n)
    rw [← early j]
    exact mem_prefixSpan f (Fin.castSucc_lt_last j)
  apply gramSchmidt_eq_of_prefix f (Fin.last n) a
  · have inPlane : f (Fin.last n) - a ∈ realNormalPlane w := by
      apply mem_normalPlane.mpr
      unfold a
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        inv_mul_cancel₀ sqNonzero, pairing, sub_self]
    let u : realNormalPlane w := ⟨f (Fin.last n) - a, inPlane⟩
    exact fullPrefix (Submodule.mem_map_of_mem (show u ∈ (⊤ : Submodule ℝ (realNormalPlane w)) from trivial))
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro impossible
      exact False.elim (lt_irrefl _ impossible)
    · intro _
      rw [early]
      unfold a
      rw [real_inner_smul_left, mem_normalPlane.mp (g k).2, mul_zero]

/-- Consequently the last Gram–Schmidt length is 1/‖w‖ exactly. -/
theorem norm_gramSchmidt_last_normal {n : ℕ} (f : Fin (n + 1) → E)
    {w : E} (wNonzero : w ≠ 0) (g : Fin n → realNormalPlane w)
    (early : ∀ j, f j.castSucc = (g j : E))
    (fullSpan : Submodule.span ℝ (Set.range g) = ⊤)
    (pairing : ⟪w, f (Fin.last n)⟫_ℝ = 1) :
    ‖gramSchmidt ℝ f (Fin.last n)‖ = 1 / ‖w‖ := by
  rw [gramSchmidt_last_normal f wNonzero g early fullSpan pairing, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖w‖))]
  field_simp [norm_ne_zero_iff.mpr wNonzero]

end KiwiLean.R189.PeelGramSchmidt
