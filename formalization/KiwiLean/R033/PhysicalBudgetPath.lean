import KiwiLean.R033.RightWholeCompact
import KiwiLean.R033.PhysicalBudgetDefinition
/-! An explicit common, nonnegative pathwise error budget for every right
frequency in [0,K], every sign and both coefficient orderings. All three raw
streams, including the middle, are retained on their actual sample space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
def wholeRightError (F:FBM (1/2))(n:ℕ)(K:ℝ)(z:Fin 3→DyadicWorld F):ℝ:=
  let h:=2*(n/4)
  (1+K)*(normalizedRightBudget F h (z 0)+normalizedRightBudget F h (z 1))+
    middleMark n ((h:ℝ)+2) (ordinaryPhysicalStream F (z 2))
def wholeRightTarget (F:FBM (1/2))(n:ℕ)(z:Fin 3→DyadicWorld F)(rev sg:Bool)(w:ℝ):ℝ:=
  let h:=2*(n/4)
  let R:ℝ:=(h:ℝ)+2
  let J:ℝ:=(n:ℝ)+4
  let v:=threePiece n h (ordinaryPhysicalStream F (z 0)) (ordinaryPhysicalStream F (z 1)) (ordinaryPhysicalStream F (z 2))
  let s:ℝ:=if sg then -1 else 1
  (exp (-(w/R)*2)*(kac (n+1) (if rev then fun i=>v (n-i) else v)).eval (s*exp (-(w/R)))-
        (rightReference F (z 0) h J sg rev w+rightReference F (z 1) h J sg (!rev) w))/sqrt R

theorem normalized_budget_id (F:FBM (1/2))(h:ℕ)(z:DyadicWorld F):
    rightBudget F z h/sqrt ((h:ℝ)+2)=normalizedRightBudget F h z:=by
  simp only [rightBudget,normalizedRightBudget,Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem whole_right_sample_error (F:FBM (1/2)){n:ℕ}(hn:Even n)(z:Fin 3→DyadicWorld F)
    (good:∀u:Fin 3,∀i,fullPrimitiveMatch F (2^i) (z u i)){K w:ℝ}(w0:0≤w)(wK:w≤K)(rev sg:Bool):
    |wholeRightTarget F n z rev sg w|≤wholeRightError F n K z:=by
  let h:=2*(n/4)
  let R:ℝ:=(h:ℝ)+2
  have P:=right_whole_compact F hn (z 0) (z 1) (ordinaryPhysicalStream F (z 2)) (good 0) (good 1) sg rev w0 wK
  have B:=div_le_div_of_nonneg_right P (sqrt_nonneg R)
  dsimp only [wholeRightTarget,wholeRightError]
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),←normalized_budget_id,←normalized_budget_id]
  exact B.trans_eq (by unfold middleMark;ring)
#print axioms whole_right_sample_error
end KiwiLean.R033
