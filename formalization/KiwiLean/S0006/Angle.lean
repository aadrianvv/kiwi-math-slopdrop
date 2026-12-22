import KiwiLean.S0006.Sections
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! S0006: angle concentration in a uniformly distributed transverse ball,
using orthogonal decomposition and inscribed/circumscribed rectangles. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace
open Set MeasureTheory MeasureTheory.Measure Metric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

noncomputable def capUpperRad : ℝ := Real.sqrt (399/400)
noncomputable def capLowerRad : ℝ := Real.sqrt (1599/1600)
noncomputable def capRho : ℝ := capUpperRad/capLowerRad

lemma capUpperRad_pos : 0 < capUpperRad := Real.sqrt_pos.2 (by norm_num)
lemma capLowerRad_pos : 0 < capLowerRad := Real.sqrt_pos.2 (by norm_num)
lemma capRho_pos : 0 < capRho := div_pos capUpperRad_pos capLowerRad_pos
lemma capRho_lt_one : capRho < 1 := (div_lt_one capLowerRad_pos).2
  (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

noncomputable def angleBad (e : F) : Set F := {x : F | (1/10:ℝ)*‖x‖ < |⟪e,x⟫_ℝ|}

omit [FiniteDimensional ℝ F] in
lemma angleBad_measurable (e : F) : MeasurableSet (angleBad e) :=
  measurableSet_lt (continuous_const.mul continuous_norm).measurable
    ((continuous_const.inner continuous_id).abs.measurable)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma projection_norm (e : F) (he : ‖e‖ = 1) (x : F) :
    ‖(ℝ ∙ e).orthogonalProjectionOnto x‖ = |⟪e,x⟫_ℝ| := by
  change ‖((ℝ ∙ e).orthogonalProjectionOnto x : F)‖ = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_singleton]
  simp [he, norm_smul]

/-- Relative angular tail in any ball centered at zero.  The formula has two
geometric-decay terms depending only on the ambient and transverse dimensions. -/
theorem angle_ball_bound (e : F) (he : ‖e‖ = 1) (r : ℝ) (hr : 0 < r) :
    volume.real (closedBall 0 r ∩ angleBad e) ≤
      ((1/2:ℝ)^(Module.finrank ℝ F) + 40*capRho^(Module.finrank ℝ F-1))*
      volume.real (closedBall (0:F) r) := by
  let K := ℝ ∙ e
  let L := Kᗮ
  let φ : F → K × L := WithLp.ofLp ∘ K.orthogonalDecomposition
  have hφ : MeasurePreserving φ volume volume :=
    (WithLp.volume_preserving_ofLp K L).comp K.orthogonalDecomposition.measurePreserving
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton he0
  have hL : Module.finrank ℝ L = Module.finrank ℝ F - 1 := by
    have hdim := K.finrank_add_finrank_orthogonal
    change Module.finrank ℝ K + Module.finrank ℝ L = Module.finrank ℝ F at hdim
    omega
  have hn (x : F) : ‖x‖^2 = ‖(φ x).1‖^2 + ‖(φ x).2‖^2 := by
    rw [← K.orthogonalDecomposition.norm_map x, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hfst (x : F) : ‖(φ x).1‖ = |⟪e,x⟫_ℝ| := by
    change ‖(K.orthogonalDecomposition x).fst‖ = _
    rw [Submodule.fst_orthogonalDecomposition_apply]
    exact projection_norm e he x
  let U := closedBall (0 : K) r ×ˢ closedBall (0 : L) (r*capUpperRad)
  let V := closedBall (0 : K) (r/40) ×ˢ closedBall (0 : L) (r*capLowerRad)
  have hUcompact : IsCompact U := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hVcompact : IsCompact V := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hUmeasure : (volume : Measure F) (φ ⁻¹' U) = volume U := by
    calc
      _ = Measure.map φ volume U := (Measure.map_apply hφ.measurable hUcompact.isClosed.measurableSet).symm
      _ = _ := by rw [hφ.map_eq]
  have hVmeasure : (volume : Measure F) (φ ⁻¹' V) = volume V := by
    calc
      _ = Measure.map φ volume V := (Measure.map_apply hφ.measurable hVcompact.isClosed.measurableSet).symm
      _ = _ := by rw [hφ.map_eq]
  have hsubU : closedBall (0:F) r ∩ angleBad e ⊆ closedBall 0 (r/2) ∪ φ ⁻¹' U := by
    intro x hx
    have hxr : ‖x‖ ≤ r := by simpa [mem_closedBall,dist_zero_right] using hx.1
    by_cases hsmall : ‖x‖ ≤ r/2
    · exact Or.inl (by simpa [mem_closedBall,dist_zero_right] using hsmall)
    · have hax : r/20 ≤ ‖(φ x).1‖ := by
        rw [hfst]
        have hbad : (1/10:ℝ)*‖x‖ < |⟪e,x⟫_ℝ| := hx.2
        linarith [hbad, lt_of_not_ge hsmall]
      have hn₁ : ‖(φ x).1‖ ≤ r := by
        apply (sq_le_sq₀ (norm_nonneg _) hr.le).1
        nlinarith [hn x, sq_nonneg ‖(φ x).2‖, pow_le_pow_left₀ (norm_nonneg x) hxr 2]
      have hax₂ : (r/20)^2 ≤ ‖(φ x).1‖^2 := pow_le_pow_left₀ (by positivity) hax 2
      have hy : ‖(φ x).2‖^2 ≤ r^2*(399/400:ℝ) := by
        nlinarith [hn x, pow_le_pow_left₀ (norm_nonneg x) hxr 2]
      have hx2 : ‖(φ x).2‖ ≤ r*capUpperRad := by
        have hs : (r*capUpperRad)^2 = r^2*(399/400:ℝ) := by
          rw [mul_pow, capUpperRad, Real.sq_sqrt (by norm_num)]
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.le capUpperRad_pos.le)).1
        linarith
      exact Or.inr ⟨by simpa [mem_closedBall,dist_zero_right] using hn₁,
        by simpa [mem_closedBall,dist_zero_right] using hx2⟩
  have hsubV : φ ⁻¹' V ⊆ closedBall (0:F) r := by
    intro x hx
    have h₁ : ‖(φ x).1‖ ≤ r/40 := by simpa [mem_closedBall,dist_zero_right] using hx.1
    have h₂ : ‖(φ x).2‖ ≤ r*capLowerRad := by simpa [mem_closedBall,dist_zero_right] using hx.2
    have h₁₂ := pow_le_pow_left₀ (norm_nonneg (φ x).1) h₁ 2
    have h₂₂ := pow_le_pow_left₀ (norm_nonneg (φ x).2) h₂ 2
    rw [mul_pow, capLowerRad, Real.sq_sqrt (by norm_num)] at h₂₂
    have hx₂ : ‖x‖^2 ≤ r^2 := by nlinarith [hn x]
    have hx' : ‖x‖ ≤ r := (sq_le_sq₀ (norm_nonneg _) hr.le).1 hx₂
    simpa [mem_closedBall,dist_zero_right] using hx'
  have hUfin : (volume : Measure F) (φ ⁻¹' U) ≠ ⊤ := by rw [hUmeasure]; exact hUcompact.measure_lt_top.ne
  have hfin : (volume : Measure F) (closedBall 0 r) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hsmallFin : (volume : Measure F) (closedBall 0 (r/2)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hcover := measureReal_mono (μ := (volume : Measure F)) hsubU (measure_union_ne_top hsmallFin hUfin)
  have hcov' := measureReal_union_le (μ := (volume : Measure F)) (closedBall 0 (r/2)) (φ ⁻¹' U)
  have hlower := measureReal_mono (μ := (volume : Measure F)) hsubV hfin
  have hUreal : (volume : Measure F).real (φ ⁻¹' U) = (volume : Measure (K × L)).real U := by simp [measureReal_def,hUmeasure]
  have hVreal : (volume : Measure F).real (φ ⁻¹' V) = (volume : Measure (K × L)).real V := by simp [measureReal_def,hVmeasure]
  rw [hVreal] at hlower
  rw [hUreal] at hcov'
  have hUV : (volume : Measure (K × L)).real U = 40*capRho^(Module.finrank ℝ F-1)*(volume : Measure (K × L)).real V := by
    change ((volume : Measure K).prod (volume : Measure L)).real U =
      40*capRho^(Module.finrank ℝ F-1)*((volume : Measure K).prod (volume : Measure L)).real V
    dsimp [U,V]
    rw [measureReal_prod_prod, measureReal_prod_prod,
      addHaar_real_closedBall' _ _ hr.le,
      addHaar_real_closedBall' _ _ (mul_nonneg hr.le capUpperRad_pos.le),
      addHaar_real_closedBall' _ _ (show 0 ≤ r/40 by positivity),
      addHaar_real_closedBall' _ _ (mul_nonneg hr.le capLowerRad_pos.le), hK,hL]
    simp only [pow_one, mul_pow, capRho, div_pow]
    field_simp [pow_ne_zero _ capLowerRad_pos.ne']
  have hUbound : (volume : Measure (K × L)).real U ≤ 40*capRho^(Module.finrank ℝ F-1)*(volume : Measure F).real (closedBall 0 r) := by
    rw [hUV]
    exact mul_le_mul_of_nonneg_left hlower (mul_nonneg (by norm_num) (pow_nonneg capRho_pos.le _))
  have hsmall : (volume : Measure F).real (closedBall 0 (r/2)) =
      (1/2:ℝ)^(Module.finrank ℝ F)*(volume : Measure F).real (closedBall 0 r) := by
    rw [addHaar_real_closedBall' _ _ (show 0 ≤ r/2 by positivity),addHaar_real_closedBall' _ _ hr.le]
    rw [show r/2 = (1/2:ℝ)*r by ring, mul_pow]
    ring
  rw [hsmall] at hcov'
  linarith

end KiwiLean.S0006
