import KiwiLean.S0002.GaugeRadialBounds
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real Set Metric Filter NormedSpace
open scoped NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual bundle of exact physical identities and metric comparison data. -/
theorem gauge_path_data (F : E→ℝ) (cF : Continuous F) (even : ∀x,F (-x)=F x) (ε : ℝ)
    (triangle : ∀x y : E,gauge F ε (x+y)≤gauge F ε x+gauge F ε y) : Nonempty (GaugePathData F ε) := by
  let N := radialGaugeNorm F even ε triangle
  obtain ⟨K,kc,up,low⟩:=radialGauge_bounds F cF ε
  change ∀x:E,N x≤K*‖x‖ at up
  change ∀x:E,‖x‖≤K*N x at low
  have lip : LipschitzWith K (N : E→ℝ) := by
    rw [lipschitzWith_iff_dist_le_mul];intro x y
    rw [Real.dist_eq,dist_eq_norm];apply abs_le.mpr
    have A := map_add_le_add N (x-y) y
    have B := map_add_le_add N (y-x) x
    rw [sub_add_cancel] at A B
    rw [show y-x= -(x-y) by abel, map_neg_eq_map] at B
    constructor <;> linarith only [A,B,up (x-y)]
  refine ⟨⟨N,fun _ ↦ rfl,gauge_abs_hom F even ε,lip.continuous,K,up,low,(K:ℝ)⁻¹,inv_pos.mpr kc,?_,?_,?_⟩⟩
  · intro x hx
    have h := up x; rw [hx] at h
    rw [←one_div,div_le_iff₀ kc];simpa only [one_mul,mul_comm (K:ℝ)] using h
  · intro x hx
    change gauge F ε (radial F ε x)=1
    rw [radial,gauge_smul_pos F ε (Real.exp_pos _),gauge,hx,normalize_eq_self_of_norm_eq_one hx,one_mul,
      neg_mul,Real.exp_neg,mul_inv_cancel₀ (Real.exp_ne_zero _)]
  · intro x hx
    have n : x≠0 := by intro z;subst x;rw [map_zero] at hx;norm_num at hx
    have h : ‖x‖=Real.exp (ε*F (NormedSpace.normalize x)) := by
      apply (div_eq_one_iff_eq (Real.exp_ne_zero _)).mp
      change ‖x‖*Real.exp (-ε*F (NormedSpace.normalize x))=1 at hx
      simpa only [neg_mul,Real.exp_neg,div_eq_mul_inv] using hx
    rw [radial,←h,norm_smul_normalize]

#print axioms gauge_path_data
end
end KiwiLean.S0002.Pullback
