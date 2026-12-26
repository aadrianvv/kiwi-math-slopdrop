import KiwiLean.S0003.BallChartSimilarity
/-! Exact similarity image of a metric target ball for arbitrary centres.
No multiplicative restriction on separation versus radius. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem physicalImage_closedBall (a c:H) {ρ:ℝ} (rp:0<ρ) (r:ℝ):
    physicalImage a ρ (closedBall c r)=closedBall (a+ρ • c) (ρ*r) :=by
  have di (x:H):dist (a+ρ • x) (a+ρ • c)=ρ*dist x c :=by
    simp only [dist_eq_norm,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
  ext y
  constructor
  · rintro ⟨x,h,rfl⟩
    exact (Metric.mem_closedBall).mpr ((di x).trans_le (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp h) rp.le))
  · intro h
    let x:=ρ⁻¹ • (y-a)
    have hx:a+ρ • x=y:=by simp [x,smul_smul,rp.ne']
    refine ⟨x,?_,hx⟩
    apply Metric.mem_closedBall.mpr
    apply le_of_mul_le_mul_left _ rp
    rw [←di x,hx]
    exact Metric.mem_closedBall.mp h

#print axioms physicalImage_closedBall
end KiwiLean.S0003
