module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Push

@[expose] public section

/-! # The deterministic geometric choice for R192, §2

Choose one representative of each line, not one for each index. Pairwise
orthogonality of the representatives bounds the number of lines by the
real dimension. A nonparallel, nonorthogonal pair then forces a genuine
change of eigendirection when its rank-one term is toggled.
-/

namespace KiwiLean.R192.StrictGeometricPair

open scoped InnerProductSpace
open Module Matrix
noncomputable section

section Covers

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Containment in at most k linear lines through the origin. The
cardinal bound is on actual submodules, not on a list of generators. -/
def CoveredByLines (s : Set E) (k : ℕ) : Prop :=
  ∃ L : Finset (Submodule ℝ E), L.card ≤ k ∧
    (∀ P ∈ L, finrank ℝ P = 1) ∧ ∀ x ∈ s, ∃ P ∈ L, x ∈ P

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- An invertible coordinate change carries a line cover to a line cover. -/
theorem CoveredByLines.image_linearEquiv {s : Set E} {k : ℕ}
    (h : CoveredByLines s k) (e : E ≃ₗ[ℝ] F) : CoveredByLines (e '' s) k := by
  classical
  obtain ⟨L, hcard, hline, hcover⟩ := h
  let transport (P : Submodule ℝ E) := P.map e.toLinearMap
  refine ⟨L.image transport, Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro P hP
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp hP
    exact (e.finrank_map_eq P₀).trans (hline P₀ hP₀)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨P, hP, hxP⟩ := hcover x hx
    exact ⟨transport P, Finset.mem_image_of_mem _ hP, ⟨x, hxP, rfl⟩⟩

/-- Line-cover containment is invariant under invertible linear changes. -/
theorem coveredByLines_image_linearEquiv_iff {s : Set E} {k : ℕ}
    (e : E ≃ₗ[ℝ] F) : CoveredByLines (e '' s) k ↔ CoveredByLines s k := by
  refine ⟨fun h => ?_, fun h => h.image_linearEquiv e⟩
  have recover : e.symm '' (e '' s) = s := by
    rw [Set.image_image]
    simp
  exact recover ▸ h.image_linearEquiv e.symm

/-- Allow different nonzero scalings at different indices, as for the
positive jump magnitudes in R192. They do not change the lines. -/
theorem coveredByLines_range_smul_iff {ι : Type*} (v : ι → E) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (k : ℕ) :
    CoveredByLines (Set.range (fun i => c i • v i)) k ↔ CoveredByLines (Set.range v) k := by
  constructor
  · rintro ⟨L, hcard, hline, hcover⟩
    refine ⟨L, hcard, hline, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, hP, hi⟩ := hcover (c i • v i) ⟨i, rfl⟩
    refine ⟨P, hP, ?_⟩
    simpa only [smul_smul, inv_mul_cancel₀ (hc i), one_smul] using P.smul_mem (c i)⁻¹ hi
  · rintro ⟨L, hcard, hline, hcover⟩
    refine ⟨L, hcard, hline, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, hP, hi⟩ := hcover (v i) ⟨i, rfl⟩
    exact ⟨P, hP, P.smul_mem (c i) hi⟩

end Covers

section Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- If every pair is parallel or orthogonal, the whole family lives in
at most dim(E) lines. The index type need not be finite. -/
theorem coveredByLines_of_parallel_or_orthogonal {ι : Type*} (v : ι → E)
    (nonzero : ∀ i, v i ≠ 0)
    (h : ∀ i j, (ℝ ∙ v i) = (ℝ ∙ v j) ∨ ⟪v i, v j⟫_ℝ = 0) :
    CoveredByLines (Set.range v) (finrank ℝ E) := by
  classical
  let Lines : Set (Submodule ℝ E) := Set.range (fun i => ℝ ∙ v i)
  have occurs (P : Lines) : ∃ i, (ℝ ∙ v i) = P.1 := P.2
  choose rep line_of_rep using occurs
  let w (P : Lines) := v (rep P)
  have independent : LinearIndependent ℝ w := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero (fun P => nonzero (rep P))
    intro P Q different
    rcases h (rep P) (rep Q) with same | orth
    · exact (different (Subtype.ext ((line_of_rep P).symm.trans (same.trans (line_of_rep Q))))).elim
    · exact orth
  let : Finite Lines := independent.finite
  let : Fintype Lines := Fintype.ofFinite _
  let cover := Finset.univ.map (Function.Embedding.subtype (· ∈ Lines))
  refine ⟨cover, ?_, ?_, ?_⟩
  · simpa [cover] using independent.fintype_card_le_finrank
  · intro P hP
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hP
    change finrank ℝ Q.1 = 1
    rw [← line_of_rep Q]
    exact finrank_span_singleton (nonzero (rep Q))
  · rintro _ ⟨i, rfl⟩
    let P : Lines := ⟨ℝ ∙ v i, i, rfl⟩
    refine ⟨P.1, Finset.mem_map.mpr ⟨P, Finset.mem_univ _, rfl⟩, ?_⟩
    exact Submodule.mem_span_singleton_self (v i)

/-- The exact deterministic pair selection from a family not contained
in a union of at most dim(E) lines. -/
theorem exists_pair_of_not_covered {ι : Type*} (v : ι → E) (nonzero : ∀ i, v i ≠ 0)
    (notCover : ¬ CoveredByLines (Set.range v) (finrank ℝ E)) :
    ∃ i j, (ℝ ∙ v i) ≠ (ℝ ∙ v j) ∧ ⟪v i, v j⟫_ℝ ≠ 0 := by
  classical
  by_contra absent
  apply notCover (coveredByLines_of_parallel_or_orthogonal v nonzero ?_)
  intro i j
  by_cases same : (ℝ ∙ v i) = (ℝ ∙ v j)
  · exact Or.inl same
  · refine Or.inr ?_
    by_contra hInner
    exact absent ⟨i, j, same, hInner⟩

/-- The same condition on the support itself, with no countability or
density premise introduced. -/
theorem exists_support_pair_of_not_covered (s : Set E) (nonzero : ∀ x ∈ s, x ≠ 0)
    (notCover : ¬ CoveredByLines s (finrank ℝ E)) :
    ∃ x ∈ s, ∃ y ∈ s, (ℝ ∙ x) ≠ (ℝ ∙ y) ∧ ⟪x, y⟫_ℝ ≠ 0 := by
  have range_s : Set.range (Subtype.val : s → E) = s := by ext x; simp
  have notRange : ¬ CoveredByLines (Set.range (Subtype.val : s → E)) (finrank ℝ E) :=
    range_s.symm ▸ notCover
  obtain ⟨x, y, hxy, hInner⟩ := exists_pair_of_not_covered (Subtype.val : s → E)
    (fun x => nonzero x x.property) notRange
  exact ⟨x, x.property, y, y.property, hxy, hInner⟩

omit [FiniteDimensional ℝ E] in
/-- Unequal lines give the actual nonparallel condition used by the
rank-one toggle, stated as exclusion of every scalar multiple. -/
theorem not_smul_of_distinct_lines {x y : E} (hy : y ≠ 0) (h : (ℝ ∙ x) ≠ (ℝ ∙ y)) :
    ∀ t : ℝ, y ≠ t • x := by
  intro t same
  have ht : t ≠ 0 := by intro zero; exact hy (by simpa [zero] using same)
  apply h
  exact Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 t ht, same.symm⟩

end Pair

section Toggle

variable {n : ℕ}

/-- Coordinate form of selection, with exactly the hypotheses consumed
by the rank-one toggle. The coordinate vectors are the actual Euclidean
components, not a chosen basis for the two-vector span. -/
theorem exists_coordinate_pair_of_not_covered {ι : Type*} (v : ι → EuclideanSpace ℝ (Fin n))
    (nonzero : ∀ i, v i ≠ 0)
    (notCover : ¬ CoveredByLines (Set.range v) n) :
    ∃ i j, i ≠ j ∧
      (∀ t : ℝ, (WithLp.ofLp (v j) : Fin n → ℝ) ≠ t • WithLp.ofLp (v i)) ∧
      (WithLp.ofLp (v i) : Fin n → ℝ) ⬝ᵥ WithLp.ofLp (v j) ≠ 0 := by
  have no : ¬ CoveredByLines (Set.range v) (finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
    simpa only [finrank_euclideanSpace_fin] using notCover
  obtain ⟨i, j, line, angle⟩ := exists_pair_of_not_covered v nonzero no
  refine ⟨i, j, ?_, ?_, ?_⟩
  · intro eq; exact line (by rw [eq])
  · intro t same
    exact not_smul_of_distinct_lines (nonzero j) line t (congrArg (WithLp.toLp 2) same)
  · intro orth
    apply angle
    rw [PiLp.inner_apply]
    simpa [dotProduct, mul_comm] using orth

/-- The actual geometric transformation from pre-anchor vectors to the
vectors used in (5): invertible coordinates and a separate nonzero
scale per index preserve the no-cover hypothesis. -/
theorem exists_pair_after_invertible_scaling {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (v : ι → E)
    (nonzero : ∀ i, v i ≠ 0) (e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (scale : ι → ℝ)
    (hscale : ∀ i, scale i ≠ 0) (notCover : ¬ CoveredByLines (Set.range v) n) :
    let z (i : ι) : EuclideanSpace ℝ (Fin n) := scale i • e (v i)
    ∃ i j, i ≠ j ∧
      (∀ t : ℝ, (WithLp.ofLp (z j) : Fin n → ℝ) ≠ t • WithLp.ofLp (z i)) ∧
      (WithLp.ofLp (z i) : Fin n → ℝ) ⬝ᵥ WithLp.ofLp (z j) ≠ 0 := by
  intro z
  have region : Set.range (fun i => e (v i)) = e '' Set.range v :=
    Set.range_comp' e v
  have hz : ∀ i, z i ≠ 0 := fun i =>
    smul_ne_zero (hscale i) (fun zero => nonzero i (e.map_eq_zero_iff.mp zero))
  have no : ¬ CoveredByLines (Set.range z) n := by
    intro covered
    apply notCover
    have withoutScales := (coveredByLines_range_smul_iff (fun i => e (v i)) scale hscale n).mp covered
    rw [region] at withoutScales
    exact (coveredByLines_image_linearEquiv_iff e).mp withoutScales
  exact exists_coordinate_pair_of_not_covered z hz no

/-- Adding w wᵀ cannot keep v an eigenvector in both matrices when
w is neither parallel nor orthogonal to v. No matrix positivity
or random labeling is needed for this deterministic implication. -/
theorem toggle_rankOne_not_eigen (X : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ)
    (notParallel : ∀ t : ℝ, w ≠ t • v) (notOrthogonal : v ⬝ᵥ w ≠ 0) :
    (∀ t : ℝ, X *ᵥ v ≠ t • v) ∨
      (∀ t : ℝ, (X + vecMulVec w w) *ᵥ v ≠ t • v) := by
  classical
  by_cases initial : ∀ t : ℝ, X *ᵥ v ≠ t • v
  · exact Or.inl initial
  · push Not at initial
    obtain ⟨s, hs⟩ := initial
    refine Or.inr ?_
    intro t ht
    rw [Matrix.add_mulVec, hs, Matrix.vecMulVec_mulVec, op_smul_eq_smul] at ht
    let z := w ⬝ᵥ v
    have hz : z ≠ 0 := by simpa [z, dotProduct_comm w v] using notOrthogonal
    have shift : z • w = (t - s) • v := by
      rw [sub_smul]
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ht)
    apply notParallel ((t - s) / z)
    calc
      w = z⁻¹ • (z • w) := by rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
      _ = z⁻¹ • ((t - s) • v) := by rw [shift]
      _ = ((t - s) / z) • v := by rw [smul_smul, div_eq_mul_inv, mul_comm]

end Toggle
end
end KiwiLean.R192.StrictGeometricPair
