import KiwiLean.R033.RightSmoothLoad
import KiwiLean.R033.HeightPolynomial
/-! An actual common high-barrier event for all (forward and reflected)
compact right frequencies from one standard Brownian motion. The event has
a mass independent of the discarded initial interval length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

theorem unit_read_height (F:FBM (1/2)){a J:ℝ}(a0:0≤a)(ab:a<1)(j1:1≤J)
    (s:Bool){w:ℝ}(w0:0≤w)(z:F.Ω):
    |unitRightRead F ab.le J (s,w) z|≤(1+w)*blockHeight F (1-a) z:=by
  let V:=fun y:ℝ=>F.B (y-a) z
  have E(y:ℝ)(hy:y∈Icc a 1):|V y|≤‖F.block (1-a) z‖:=by
    simp only [V,←Real.norm_eq_abs]
    rw [←F.block_rescale (sub_pos.mpr ab) (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a)]
    exact (F.block (1-a) z).norm_coe_le_norm _
  have B:=rightFrequency_block_gap (ι:=Fin 0) a0 ab.le j1 (show (0:ℝ)<1 by norm_num)
    (show 1-a≤1 by linarith only [a0]) w0 s (fun _=>0) (fun _=>0) (fun i=>Fin.elim0 i)
    V ((F.paths z).comp (continuous_id.sub continuous_const)) (M:=‖F.block (1-a) z‖)
    (fun y hy=>by simpa only [Finset.univ_eq_empty,Finset.sum_empty,zero_sub,abs_neg] using E y hy)
  have read:unitRightRead F ab.le J (s,w) z=
      endpointIntegral a 1 (rightWeight s w 1 J) (fun y=>rightSlope s w 1*rightWeight s w 1 J y) V:=
    smoothBrown_physical F ab _ z
  rw [read]
  have hnorm:‖F.block (1-a) z‖≤blockHeight F (1-a) z:=by
    rw [blockHeight,le_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr ab))]
    exact mul_le_of_le_one_right (norm_nonneg _) ((Real.sqrt_le_one).2 (by linarith only [a0]))
  simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_sub,abs_neg] at B
  exact B.trans (mul_le_mul_of_nonneg_left hnorm (by linarith only [w0]))

theorem positive_uniform_right_high_wall (F:FBM (1/2)){K:ℝ}(k0:0≤K):
    ∃M H:ℝ,0≤M ∧ 0<H ∧ ∀{a J:ℝ},∀(_a0:0≤a)(ab:a<1),1≤J→
      H≤F.μ.real {z|∀i:Bool×ℝ,i.2∈Icc 0 K→unitRightRead F ab.le J i z≤M}:=by
  obtain ⟨D,H,d0,hp,eq⟩:=uniform_fresh_height F
  refine ⟨(1+K)*D,H,mul_nonneg (by linarith) d0,hp,?_⟩
  intro a J a0 ab j1
  rw [←eq (sub_pos.mpr ab)]
  apply measureReal_mono (h₂:=measure_ne_top F.μ _)
  intro z hz i wi
  exact (le_abs_self _).trans ((unit_read_height F a0 ab j1 i.1 wi.1 z).trans (mul_le_mul
    (by linarith only [wi.2]:1+i.2≤1+K) hz (blockHeight_nonneg F _ z) (by linarith only [k0])))
#print axioms positive_uniform_right_high_wall
end KiwiLean.R033
