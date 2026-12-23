import KiwiLean.S0006.Sections
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! S0006: the boundary is a regular real-analytic hypersurface.  A polynomial
level equation avoids proving analyticity of the square-root expression. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def boundaryPoly (e x : E) : ℝ :=
  (‖x‖^2-(3/5:ℝ)*(axial e x)^2)^2-‖x‖^2

lemma boundaryPoly_analytic (e x : E) : AnalyticAt ℝ (boundaryPoly e) x := by
  have hnorm : AnalyticAt ℝ (fun y : E => ‖y‖^2) x := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact ((innerSL ℝ (E:=E)).analyticAt_bilinear (x,x)).comp₂ analyticAt_id analyticAt_id
  have hax : AnalyticAt ℝ (fun y : E => axial e y) x :=
    (innerSL ℝ e).analyticAt x
  unfold boundaryPoly
  exact ((hnorm.sub ((analyticAt_const (v := (3/5:ℝ))).mul (hax.pow 2))).pow 2).sub hnorm

lemma poly_radial (e x : E) (t : ℝ) :
    boundaryPoly e (t • x) = t^4*(‖x‖^2-(3/5:ℝ)*(axial e x)^2)^2-t^2*‖x‖^2 := by
  simp only [boundaryPoly,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,map_smul,smul_eq_mul]
  ring

lemma hourglass_poly_iff (e x : E) (he : ‖e‖ = 1) :
    x ∈ hourglass e ↔ boundaryPoly e x ≤ 0 := by
  change gauge (axial e) x ≤ 1 ↔ _
  rw [gauge_unit_iff]
  have hap : (axial e x)^2 ≤ ‖x‖^2 := by nlinarith [norm_decompose e he x,sq_nonneg ‖transverse e x‖]
  have hA : 0 ≤ ‖x‖^2-(3/5:ℝ)*(axial e x)^2 := by nlinarith [sq_nonneg ‖x‖]
  unfold boundaryPoly
  constructor
  · intro h
    have hb : ‖x‖^2-(3/5:ℝ)*(axial e x)^2 ≤ ‖x‖ := by linarith
    nlinarith [pow_le_pow_left₀ hA hb 2]
  · intro h
    by_contra! h'
    have hb : ‖x‖ < ‖x‖^2-(3/5:ℝ)*(axial e x)^2 := by linarith
    nlinarith [pow_lt_pow_left₀ hb (norm_nonneg x) (by decide : 2 ≠ 0)]

lemma poly_nonzero_eq_gauge (e x : E) (he : ‖e‖ = 1) (hx : x ≠ 0) :
    boundaryPoly e x = 0 ↔ gauge (axial e) x = 1 := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hap : (axial e x)^2 ≤ ‖x‖^2 := by nlinarith [norm_decompose e he x,sq_nonneg ‖transverse e x‖]
  have hA : 0 ≤ ‖x‖^2-(3/5:ℝ)*(axial e x)^2 := by nlinarith [sq_nonneg ‖x‖]
  unfold gauge boundaryPoly
  constructor
  · intro h
    have h' : ‖x‖^2-(3/5:ℝ)*(axial e x)^2 = ‖x‖ := by
      apply (sq_eq_sq₀ hA hnorm.le).1
      linarith
    field_simp [hnorm.ne']; nlinarith
  · intro h
    field_simp [hnorm.ne'] at h
    have h' : ‖x‖^2-(3/5:ℝ)*(axial e x)^2 = ‖x‖ := by nlinarith
    rw [h']; ring

/-- The nonzero zero set of the polynomial is the actual topological
boundary.  The zero at the origin is in the interior, not on the boundary. -/
theorem frontier_hourglass_poly (e : E) (he : ‖e‖ = 1) :
    frontier (hourglass e) = {x : E | x ≠ 0 ∧ boundaryPoly e x = 0} := by
  rw [frontier, (hourglass_closed e).closure_eq]
  ext x
  constructor
  · rintro ⟨hx,hint⟩
    have hx0 : x ≠ 0 := by
      intro h; subst x
      apply hint
      apply mem_interior_iff_mem_nhds.2
      exact Filter.mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one)
        (Metric.ball_subset_closedBall.trans (hourglass_ball_subset e))
    have hp := (hourglass_poly_iff e x he).mp hx
    refine ⟨hx0,le_antisymm hp ?_⟩
    by_contra! hneg
    apply hint
    have hopen : IsOpen {v : E | boundaryPoly e v < 0} :=
      isOpen_lt (continuous_iff_continuousAt.2 (fun v => (boundaryPoly_analytic e v).continuousAt)) continuous_const
    exact interior_maximal (fun v hv => (hourglass_poly_iff e v he).mpr hv.le) hopen hneg
  · rintro ⟨hx0,hpoly⟩
    refine ⟨(hourglass_poly_iff e x he).mpr hpoly.le,?_⟩
    intro hint
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let t := 1+ε/(2*‖x‖)
    have ht : 1 < t := by dsimp [t]; exact lt_add_of_pos_right _ (div_pos hε (by positivity))
    have hdist : dist (t • x) x < ε := by
      have heq : t • x - x = (t-1) • x := by rw [sub_smul,one_smul]
      rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      dsimp [t]
      have h' : (1+ε/(2*‖x‖)-1)*‖x‖=ε/2 := by field_simp [hn.ne']; ring
      linarith
    have hs : gauge (axial e) (t • x) ≤ 1 := hball hdist
    rw [gauge_smul _ _ _ (by linarith), (poly_nonzero_eq_gauge e x he hx0).mp hpoly, mul_one] at hs
    linarith

/-- The derivative of the analytic defining polynomial is nonzero at every
boundary point: its value along the radial direction is 2‖x‖². -/
theorem boundary_regular (e x : E) (_hx : x ≠ 0) (hpoly : boundaryPoly e x = 0) :
    fderiv ℝ (boundaryPoly e) x x = 2*‖x‖^2 := by
  have hA : (‖x‖^2-(3/5:ℝ)*(axial e x)^2)^2 = ‖x‖^2 := by
    unfold boundaryPoly at hpoly; linarith
  have hp : HasDerivAt (fun t : ℝ => boundaryPoly e (t • x)) (2*‖x‖^2) 1 := by
    simp_rw [poly_radial,hA]
    have h := HasDerivAt.sub (((hasDerivAt_id' (1:ℝ)).pow 4).mul_const (‖x‖^2))
      (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (‖x‖^2))
    convert h using 1
    norm_num
    ring
  have h' := (boundaryPoly_analytic e x).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have hc := (show HasFDerivAt (boundaryPoly e) (fderiv ℝ (boundaryPoly e) x) ((1:ℝ) • x) by simpa using h').comp_hasDerivAt (1:ℝ) hline
  exact hc.unique hp

/-- At each boundary point the defining polynomial is analytic with surjective
derivative. Its open nonzero locus excludes the extraneous polynomial zero 0. -/
theorem analytic_regular_boundary (e : E) (he : ‖e‖ = 1) :
    IsOpen ({0}ᶜ : Set E) ∧
      frontier (hourglass e) = ({0}ᶜ : Set E) ∩ (boundaryPoly e) ⁻¹' ({0} : Set ℝ) ∧
      ∀ x ∈ frontier (hourglass e), AnalyticAt ℝ (boundaryPoly e) x ∧
        Function.Surjective (fderiv ℝ (boundaryPoly e) x) := by
  refine ⟨isClosed_singleton.isOpen_compl, ?_, ?_⟩
  · rw [frontier_hourglass_poly e he]
    rfl
  · intro x hx
    rw [frontier_hourglass_poly e he] at hx
    obtain ⟨hx0, hp⟩ := hx
    refine ⟨boundaryPoly_analytic e x, ?_⟩
    intro z
    refine ⟨(z / (2*‖x‖^2)) • x, ?_⟩
    rw [map_smul, smul_eq_mul, boundary_regular e x hx0 hp,
      div_mul_cancel₀ _ (by have := norm_pos_iff.mpr hx0; positivity)]

/-- The distance to the unique boundary point on a unit ray. -/
noncomputable def radialRadius (e : E) (u : Metric.sphere (0:E) 1) : ℝ :=
  (1-(3/5:ℝ)*(axial e u)^2)⁻¹

private lemma unit_axial_denom (e : E) (he : ‖e‖=1) (u : Metric.sphere (0:E) 1) :
    0 < 1-(3/5:ℝ)*(axial e u)^2 := by
  have hu : ‖(u:E)‖=1 := by simp
  have h := norm_decompose e he (u:E)
  rw [hu] at h
  nlinarith [sq_nonneg ‖transverse e u‖]

theorem radialRadius_continuous (e : E) (he : ‖e‖=1) : Continuous (radialRadius e) := by
  unfold radialRadius
  exact (continuous_const.sub (continuous_const.mul
    ((continuous_const.inner continuous_subtype_val).pow 2))).inv₀ (fun u => (unit_axial_denom e he u).ne')

theorem radialRadius_pos (e : E) (he : ‖e‖=1) (u : Metric.sphere (0:E) 1) :
    0 < radialRadius e u := inv_pos.mpr (unit_axial_denom e he u)

/-- Exact radial representation, in addition to mere star-convexity. -/
theorem radial_hourglass (e : E) (he : ‖e‖=1) (u : Metric.sphere (0:E) 1)
    (t : ℝ) (ht : 0 ≤ t) :
    t • (u:E) ∈ hourglass e ↔ t ≤ radialRadius e u := by
  have hu : ‖(u:E)‖=1 := by simp
  change gauge (axial e) (t • (u:E)) ≤ 1 ↔ _
  rw [gauge_smul _ _ _ ht]
  simp only [gauge,hu,div_one,radialRadius,← one_div,le_div_iff₀ (unit_axial_denom e he u)]

#print axioms analytic_regular_boundary
#print axioms radial_hourglass
end KiwiLean.S0006
