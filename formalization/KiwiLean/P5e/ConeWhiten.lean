import KiwiLean.P5e.ConeColor
import KiwiLean.P5e.ConeCells

/-! The inverse square root and the transformed cone, in Euclidean
coordinates. Exact equality holds at each finite mesh, before taking
any limiting exponent. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory ProbabilityTheory KiwiLean.P5d KiwiLean.P5e.RestartD KiwiLean.P5e.Squash
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {K : Set (Euclid d)} {v : Euclid d}

def whiten (S : Matrix (Fin d) (Fin d) ℝ) : Euclid d →L[ℝ] Euclid d :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹

def whiteCone (S : Matrix (Fin d) (Fin d) ℝ) (K : Set (Euclid d)) := color S ⁻¹' K

private theorem root_unit (hs : S.PosDef) : IsUnit (CFC.sqrt S).det := by
  have hh := hs.det_pos
  have ht := CFC.sqrt_mul_sqrt_self S hs.posSemidef.nonneg
  rw [← ht,Matrix.det_mul] at hh
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hh.ne')

theorem color_whiten (hs : S.PosDef) (x : Euclid d) : color S (whiten S x) = x := by
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) *
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹) x = x
  rw [← map_mul,Matrix.mul_nonsing_inv _ (root_unit hs),map_one]
  rfl

theorem whiten_color (hs : S.PosDef) (x : Euclid d) : whiten S (color S x) = x := by
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ *
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) x = x
  rw [← map_mul,Matrix.nonsing_inv_mul _ (root_unit hs),map_one]
  rfl

theorem whiteCone_image (hs : S.PosDef) (K : Set (Euclid d)) :
    whiteCone S K = whiten S '' K := by
  ext x
  constructor
  · exact fun h ↦ ⟨color S x,h,whiten_color hs x⟩
  rintro ⟨z,hz,rfl⟩
  change color S (whiten S z) ∈ K
  rwa [color_whiten hs]

theorem white_pointed (hs : S.PosDef) (hk : Pointed K) : Pointed (whiteCone S K) := by
  unfold whiteCone
  refine ⟨hk.closed.preimage (color S).continuous,?_,?_,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    rw [Set.mem_preimage,map_add,map_smul,map_smul]
    exact hk.convex hx hy ha hb hab
  · rw [Set.mem_preimage,map_zero]
    exact hk.zero
  · intro a ha x hx
    rw [Set.mem_preimage,map_smul]
    exact hk.smul a ha _ hx
  · intro x hx hy
    rw [Set.mem_preimage,map_neg] at hy
    have hz := hk.pointed (color S x) hx hy
    rw [← whiten_color hs x,hz,map_zero]

theorem white_interior (hs : S.PosDef) (hv : v ∈ interior K) :
    whiten S v ∈ interior (whiteCone S K) := by
  apply interior_maximal (Set.preimage_mono interior_subset)
    (isOpen_interior.preimage (color S).continuous)
  rwa [Set.mem_preimage,color_whiten hs]

theorem whiten_ne_zero (hs : S.PosDef) (hv : v ≠ 0) : whiten S v ≠ 0 := by
  intro h
  apply hv
  rw [← color_whiten hs v,h,map_zero]

theorem cells_color (S : Matrix (Fin d) (Fin d) ℝ) (K : Set (VectorD d))
    (N : ℕ) (f : WalkPath d) :
    cells K N (colorPath S f) = cells ((colorVec S) ⁻¹' K) N f := by
  have hh : hits K N (colorPath S f) = hits ((colorVec S) ⁻¹' K) N f := by
    funext s
    apply propext
    have he (t : ↥unitInterval) : colorPath S f t = colorVec S (f t) := rfl
    simp only [hits,tracks,Step,he,Set.mem_preimage,map_sub]
  rw [cells,cells,hh]

theorem cellAvg_color (S : Matrix (Fin d) (Fin d) ℝ) {L : Set (VectorD d)}
    (hk : IsClosed L) (N : ℕ) :
    cellAvg L N (wiener S) = cellAvg ((colorVec S) ⁻¹' L) N (standard d) := by
  have hl : HasLaw (colorPath S) (wiener S : Measure (WalkPath d))
      (standard d : Measure (WalkPath d)) :=
    ⟨(color_cont S).measurable.aemeasurable,color_wiener S⟩
  unfold cellAvg
  rw [← hl.integral_comp (cells_int hk N (wiener S : Measure (WalkPath d))).aestronglyMeasurable]
  simp only [Function.comp_def,cells_color]

theorem exponent_color (S : Matrix (Fin d) (Fin d) ℝ) {L : Set (VectorD d)}
    (hk : IsClosed L) :
    exponent L (wiener S) = exponent ((colorVec S) ⁻¹' L) (standard d) := by
  exact congrArg rateInf (funext fun m ↦ cellAvg_color S hk (2^m))

theorem exponent_whiten (S : Matrix (Fin d) (Fin d) ℝ) (hk : IsClosed K) :
    exponent ((toEuclidean d) ⁻¹' K) (wiener S) =
      exponent ((toEuclidean d) ⁻¹' whiteCone S K) (standard d) := by
  have he : (colorVec S) ⁻¹' ((toEuclidean d) ⁻¹' K) =
      (toEuclidean d) ⁻¹' whiteCone S K := by
    ext x
    have hx : toEuclidean d (colorVec S x) = color S (toEuclidean d x) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply _
    simp only [whiteCone,Set.mem_preimage,hx]
  rw [exponent_color S (hk.preimage (toEuclidean d).continuous),he]

#print axioms whiteCone_image
#print axioms white_pointed
#print axioms cellAvg_color
#print axioms exponent_whiten
end
end KiwiLean.P5e.KOrder