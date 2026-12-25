import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Exact simultaneous choice of the derivative/moment exponents in the
rare-event transfer; works for *every* logarithmic second moment above 3. -/
noncomputable section
namespace KiwiLean.R033
theorem physical_holder_choice {γ β:ℝ}(hg:3<γ)(hb:β≤1/4):
    ∃p r:ℝ,1<p ∧ p<(γ-1)/2 ∧ 0<r ∧ r<1 ∧ 6*(β+1/48)<2*r ∧ 1<r*(γ-2*p):=by
  let p:ℝ:=(γ+1)/4
  have den:1<γ-2*p:=by dsimp only [p];linarith
  have a:(13/16:ℝ)<1:=by norm_num
  have b:1/(γ-2*p)<1:=(div_lt_one (by linarith)).mpr den
  obtain ⟨r,lt,rr⟩:=exists_between (max_lt_iff.mpr ⟨a,b⟩)
  have t:(13/16:ℝ)<r:=(le_max_left _ _).trans_lt lt
  have u:1/(γ-2*p)<r:=(le_max_right _ _).trans_lt lt
  refine ⟨p,r,?_,?_,by linarith only [t],rr,by linarith only [hb,t],(div_lt_iff₀ (by linarith only [den])).mp u⟩ <;> dsimp only [p] <;> linarith only [hg]
#print axioms physical_holder_choice
end KiwiLean.R033
