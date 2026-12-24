import KiwiLean.R398.GraphArmProjection
import KiwiLean.R398.PolygonTransfer

/-!
# Graph-radius corollary of the uniform arm estimate

The threshold event is a literal nearest-neighbor graph radius
test. Its prefactor is the same microscopic constant multiplied by
the conformal factor of the unit graph ball.
-/

namespace KiwiLean.R398

open Filter MeasureTheory Real Set
open KiwiLean.R404.Triangular
open scoped ENNReal Topology
noncomputable section

theorem graphArm_eq_polygonHit {r : ℝ} (hr : 0 ≤ r) :
    graphArmEvent r = polygonHit 6 (fun i => r*graphThreshold i) := by
  ext ω
  rw [polygonHit,mem_iUnion]
  constructor
  · rintro ⟨x,hx,big⟩
    have neg := mt (graphCut_iff x r).mp big.not_ge
    push Not at neg
    obtain ⟨i,hi⟩ := neg
    exact ⟨i,x,mem_insert_of_mem _ hx,hi⟩
  rintro ⟨i,x,hx,hi⟩
  rcases hx with rfl|hx
  · rw [equilateral_zero,project_zero] at hi
    have g := graphThreshold_range i
    exact (hi.not_ge (mul_nonneg hr ((by positivity : 0 ≤ 1/((2:ℕ):ℝ)).trans g.1))).elim
  exact ⟨x,hx,lt_of_not_ge (fun e => hi.not_ge ((graphCut_iff x r).mpr e i))⟩

def graphCoefficient (c : ℝ) := polygonCoefficient c 6 graphThreshold

def GraphPrefactor (c η : ℝ) : Prop :=
  0 < graphCoefficient c ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop,
    |r ^ oneArmExponent * criticalLaw.real (graphArmEvent r) - graphCoefficient c| ≤ K * r ^ (-η)

theorem graphPrefactor_of_uniform {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (h : Arm.UniformPrefactor c η) : GraphPrefactor c (min η 1) := by
  obtain ⟨A,eq,rate⟩ := polygonAsymptotic_of_uniformPrefactor hc hη h
  have rad : 0 < polygonCrad 6 graphThreshold :=
    lt_of_lt_of_le (by positivity)
      (polygonCrad_bounds (by decide : 2 ≤ 6) (by decide : (0:ℕ)<2) graphThreshold_range).1
  have nonneg := A.error_nonneg
  have nn : 0 ≤ A.error * ((2:ℕ):ℝ)^(oneArmExponent+min η 1) := by positivity
  refine ⟨mul_pos hc (Real.rpow_pos_of_pos rad _),_+1,add_pos_of_nonneg_of_pos nn zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop (((2:ℕ):ℝ)*A.scale),eventually_ge_atTop (0:ℝ)] with r hr rp
  have bound := A.estimate (by decide : 2 ≤ 6) (by decide : (0:ℕ)<2) hr graphThreshold_range
  rw [eq,rate,← graphArm_eq_polygonHit rp] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg rp _))

end
end KiwiLean.R398
