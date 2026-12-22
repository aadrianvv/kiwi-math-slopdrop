import KiwiLean.S0006.VariableGaugeSharp
import KiwiLean.S0006.Coordinates
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The inverse Gram statistic for actual sampled linear spans.  Its extremum
and the convexity threshold here are exact, without a condition-number loss. -/
namespace KiwiLean.S0006
open Set Matrix WithLp
open scoped BigOperators InnerProductSpace Matrix
set_option linter.unusedSectionVars false

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Q = hᵀG⁻¹h from the sampled transverse columns. -/
noncomputable def inverseGramQ (w : ι → F) (h : ι → ℝ) : ℝ :=
  h ⬝ᵥ ((Matrix.gram ℝ w)⁻¹ *ᵥ h)

private lemma gram_solve (w : ι → F) (hw : LinearIndependent ℝ w) (h : ι → ℝ) :
    Matrix.gram ℝ w *ᵥ ((Matrix.gram ℝ w)⁻¹ *ᵥ h) = h := by
  have hd : IsUnit (Matrix.gram ℝ w).det := isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hw)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hd,Matrix.one_mulVec]

private lemma gram_inner (w : ι → F) (hw : LinearIndependent ℝ w) (h b : ι → ℝ) :
    ⟪∑ i, b i • w i, ∑ i, (((Matrix.gram ℝ w)⁻¹ *ᵥ h) i) • w i⟫_ℝ = h ⬝ᵥ b := by
  rw [← Matrix.star_dotProduct_gram_mulVec,gram_solve _ hw, star_trivial]
  exact dotProduct_comm _ _

theorem inverseGramQ_norm (w : ι → F) (hw : LinearIndependent ℝ w) (h : ι → ℝ) :
    ‖∑ i, (((Matrix.gram ℝ w)⁻¹ *ᵥ h) i) • w i‖^2 = inverseGramQ w h := by
  rw [← real_inner_self_eq_norm_sq]
  exact gram_inner _ hw _ _

theorem inverseGramQ_nonneg (w : ι → F) (hw : LinearIndependent ℝ w) (h : ι → ℝ) :
    0 ≤ inverseGramQ w h := (inverseGramQ_norm w hw h) ▸ sq_nonneg _

theorem inverseGramQ_CS (w : ι → F) (hw : LinearIndependent ℝ w) (h b : ι → ℝ) :
    (h ⬝ᵥ b)^2 ≤ inverseGramQ w h * ‖∑ i, b i • w i‖^2 := by
  let u := ∑ i, b i • w i
  let z := ∑ i, (((Matrix.gram ℝ w)⁻¹ *ᵥ h) i) • w i
  have H := abs_real_inner_le_norm u z
  have Hsq := pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [sq_abs,mul_pow,gram_inner _ hw _ _,inverseGramQ_norm _ hw _] at Hsq
  simpa only [mul_comm] using Hsq

/-- Attainment at G⁻¹h gives necessity as well as sufficiency, including h=0. -/
theorem inverseGramQ_bound_iff (w : ι → F) (hw : LinearIndependent ℝ w) (h : ι → ℝ)
    {k : ℝ} (hk : 0 ≤ k) :
    (∀ b : ι → ℝ, k*(h ⬝ᵥ b)^2 ≤ ‖∑ i, b i • w i‖^2) ↔ k*inverseGramQ w h ≤ 1 := by
  constructor
  · intro hb
    have H := hb ((Matrix.gram ℝ w)⁻¹ *ᵥ h)
    rw [inverseGramQ_norm _ hw _] at H
    change k*(inverseGramQ w h)^2 ≤ inverseGramQ w h at H
    have hQ := inverseGramQ_nonneg _ hw h
    rcases eq_or_lt_of_le hQ with hz | hp
    · simp [← hz]
    · apply (le_of_mul_le_mul_right _ hp : k*inverseGramQ w h ≤ (1:ℝ))
      nlinarith
  · intro hQ b
    have h₁ := mul_le_mul_of_nonneg_left (inverseGramQ_CS w hw h b) hk
    have h₂ := mul_le_mul_of_nonneg_right hQ (sq_nonneg ‖∑ i, b i • w i‖)
    linarith

noncomputable def sampleColumn (h : ι → ℝ) (w : ι → F) (i : ι) : WithLp 2 (ℝ × F) :=
  toLp 2 (h i,w i)

lemma column_combination (h : ι → ℝ) (w : ι → F) (b : ι → ℝ) :
    Fintype.linearCombination ℝ (sampleColumn h w) b = toLp 2 (h ⬝ᵥ b, ∑ i, b i • w i) := by
  apply (WithLp.linearEquiv 2 ℝ (ℝ × F)).injective
  simp only [Fintype.linearCombination_apply,map_sum,map_smul]
  change ∑ i, b i • (h i,w i) = (h ⬝ᵥ b,∑ i, b i • w i)
  ext
  · simp [Prod.fst_sum,dotProduct,mul_comm]
  · simp [Prod.snd_sum]

lemma column_linearIndependent (h : ι → ℝ) (w : ι → F) (hw : LinearIndependent ℝ w) :
    LinearIndependent ℝ (sampleColumn h w) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro b hb
  apply hw
  change Fintype.linearCombination ℝ (sampleColumn h w) b = 0 at hb
  rw [column_combination] at hb
  exact congrArg (fun p : WithLp 2 (ℝ × F) => (ofLp p).2) hb

/-- The manuscript's exact event, for the actual span of the sample columns:
convexity iff Q ≤ 1/(2α−1), for k≥2. -/
theorem convex_sampled_span_iff_inverseGramQ [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (h : ι → ℝ) (w : ι → F)
    (hw : LinearIndependent ℝ w) (hd : 2 ≤ Fintype.card ι)
    {α : ℝ} (ha : 1/2 < α) (ha1 : α < 1) :
    Convex ℝ ({x : WithLp 2 (ℝ × F) | paramGauge α (axial (axis F)) x ≤ 1} ∩
      (Submodule.span ℝ (range (sampleColumn h w)) : Set (WithLp 2 (ℝ × F)))) ↔
      inverseGramQ w h ≤ 1/(2*α-1) := by
  let S := Submodule.span ℝ (range (sampleColumn h w))
  have hd' : 2 ≤ Module.finrank ℝ S := by
    rw [show Module.finrank ℝ S = Fintype.card ι from finrank_span_eq_card (column_linearIndependent h w hw)]
    exact hd
  have hk : 0 < 2*α-1 := by linarith
  have hcrit := convex_param_subspace_iff α (by linarith) ha1 (axis F) axis_unit S hd'
  rw [hcrit,le_div_iff₀ hk,mul_comm (inverseGramQ w h) (2*α-1),← inverseGramQ_bound_iff w hw h hk.le]
  have hmem : ∀ x : WithLp 2 (ℝ × F), x ∈ S ↔ ∃ b : ι → ℝ,
      toLp 2 (h ⬝ᵥ b, ∑ i, b i • w i) = x := by
    intro x
    change x ∈ Submodule.span ℝ (range (sampleColumn h w)) ↔ _
    rw [← Fintype.range_linearCombination]
    simp only [LinearMap.mem_range,column_combination]
  constructor
  · intro H b
    have hb := H _ ((hmem _).mpr ⟨b,rfl⟩)
    rw [axial_coord,coord_norm_sq] at hb
    dsimp only at hb
    linarith
  · intro H x hx
    obtain ⟨b,rfl⟩ := (hmem _).mp hx
    rw [axial_coord,coord_norm_sq]
    dsimp only
    linarith [H b]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.convex_sampled_span_iff_inverseGramQ
