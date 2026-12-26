import KiwiLean.R007.ExactPinnedRecordCoordinates
/-! Full finite-dimensional probability bridge from the actual
lattice area to a prescribed-charge four-wing isonormal profile.
This uses arbitrary simultaneous continuous wing probes, including
count, area and every finite mesh of row or column cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
abbrev WingProfile:=C(ℝ,ℝ)×C(ℝ,ℝ)
def weightedProfile {j:ℕ}(F:Fin j→WingProfile)(t:RecordSpace j):WingProfile:=∑i,t i • F i
theorem weightedProfile_eval {j:ℕ}(F:Fin j→WingProfile)(t:RecordSpace j)(y:ℝ):
    (weightedProfile F t).1 y=⟪cmVec (fun i=>(F i).1) y,t⟫ ∧
     (weightedProfile F t).2 y=⟪cmVec (fun i=>(F i).2) y,t⟫:=by
  let ev : C(ℝ,ℝ)→ₗ[ℝ]ℝ := (ContinuousMap.evalCLM ℝ y).toLinearMap
  have E (A:WingProfile→ₗ[ℝ]C(ℝ,ℝ)) :
      ev (A (weightedProfile F t)) = ∑i, t i * ev (A (F i)) := by
    change (ev.comp A) (∑i,t i • F i)=_
    simp only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply]
  constructor
  · rw [PiLp.inner_apply];simp only [Real.inner_apply,cmVec,PiLp.toLp_apply]
    exact (E (LinearMap.fst ℝ _ _)).trans (sum_congr rfl (fun i _=>mul_comm _ _))
  · rw [PiLp.inner_apply];simp only [Real.inner_apply,cmVec,PiLp.toLp_apply]
    exact (E (LinearMap.snd ℝ _ _)).trans (sum_congr rfl (fun i _=>mul_comm _ _))

def physicalResidual {a b:ℝ}(p:0<a)(h:a≤b)(s:Bool):WingProfile→ₗ[ℝ]FourWing a b:=
  (pinnedMap (truePin p h)).comp (asWingLoads p h s)
def physicalShift {a b:ℝ}(p:0<a)(h:a≤b)(s:Bool)(z:Bool→ℝ):WingProfile→ₗ[ℝ]ℝ:=
  (pinValue (truePin p h) z).comp (asWingLoads p h s)


#print axioms weightedProfile_eval
end KiwiLean.R007.BlockFourier.MacroBridge
