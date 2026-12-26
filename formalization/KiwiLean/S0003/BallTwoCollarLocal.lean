import KiwiLean.S0003.BallTwoCollarChart
import KiwiLean.S0003.BallTwoCollarConstants
/-! Single-coordinate-chart lower at two independently chosen radii. Each
separated component may use its own orthonormal chart and its own test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_two_collar_local_cost (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (bp:0<β) (dim:Module.finrank ℝ H=β+2) (F:H→ℝ) (sm:ContDiff ℝ 1 F)
    (a:H) (e:sphere (0:H) 1) {s ρ L R ε:ℝ} (sp:0≤s) (rp:0<ρ)
    (l50:50≤L) (ep:0<ε) (e1:ε≤1) (outer:2*(ρ*L)≤R)
    (dom:∀x∈(closedBall a ρ ∪ closedBall (a+s • (e:H)) ρ),1≤F x):
    ρ^β*((β:ℝ)*μ.toSphere.real univ)*(1+twoBallGain (Module.finrank ℝ H)*min (s/ρ) 1)*(1-ε) ≤
      (∫x in twoChart a (a+s • (e:H)) (2*(ρ*L)),‖fderiv ℝ F x‖^2 ∂μ) +
      (16*50^β/(ε*L^β))*(∫x in twoChart a (a+s • (e:H)) (2*R),‖fderiv ℝ F x‖^2 ∂μ) +
      ((4*2^(β+2)*(β:ℝ)*50^β*ρ^β)/(ε*R^(β+2)))*
        (∫x in twoChart a (a+s • (e:H)) (2*R),(F x)^2 ∂μ) :=by
  let z:=a+s • (e:H)
  let r:=2*(ρ*L)
  let E:=fun w=>∫x in twoChart a z w,‖fderiv ℝ F x‖^2 ∂μ
  let M:=fun w=>∫x in twoChart a z w,(F x)^2 ∂μ
  let c:=(β:ℝ)*50^β*ρ^β/(ε*(ρ*L)^(β+2))
  have lp:0<L:=by linarith
  have rpos:0<r:=by dsimp only [r];positivity
  have Rp:0<R:=rpos.trans_le outer
  have c0:0≤c:=by dsimp only [c];positivity
  have lower:=actual_physical_chart_cost μ β bp dim F sm a e rp sp l50 ep e1 dom
  change _ ≤ E r+c*M r at lower
  have budget:=actual_nested_chart_mass μ β bp (by omega) F (fderiv ℝ F)
    (fun x=>(sm.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
    (sm.continuous_fderiv one_ne_zero) a z rpos.le outer Rp
  change M r ≤ (4*r^2/(β:ℝ))*E (2*R)+(4*r^(β+2)/R^(β+2))*M (2*R) at budget
  have q:=lower.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left budget c0))
  have eId:c*(4*r^2/(β:ℝ))=16*50^β/(ε*L^β):=two_collar_energy_coefficient β bp rp lp ep
  have mId:c*(4*r^(β+2)/R^(β+2))=(4*2^(β+2)*(β:ℝ)*50^β*ρ^β)/(ε*R^(β+2)):=
    two_collar_mass_coefficient β rp lp Rp ep
  change _ ≤ E r+(16*50^β/(ε*L^β))*E (2*R)+
    ((4*2^(β+2)*(β:ℝ)*50^β*ρ^β)/(ε*R^(β+2)))*M (2*R)
  rw [←eId,←mId]
  exact q.trans_eq (by ring)

#print axioms actual_two_collar_local_cost
end KiwiLean.S0003
