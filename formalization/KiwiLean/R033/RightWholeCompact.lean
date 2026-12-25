import KiwiLean.R033.RightMiddleAbs
import KiwiLean.R033.RightReferenceDefs
/-! Simultaneous four compact right-end estimates for the *whole actual*
finite polynomial. Its comparison uses the true two independent coupled
ends, leaves at most three independent middle coefficients unmatched, and
is valid uniformly all the way through w=0. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem right_whole_compact (F:FBM (1/2)){n:ℕ}(hn:Even n)(L U:DyadicWorld F)(M:ℕ→ℝ)
    (gL:∀i,fullPrimitiveMatch F (2^i) (L i))(gU:∀i,fullPrimitiveMatch F (2^i) (U i))
    (sg rev:Bool){K w:ℝ}(w0:0≤w)(wK:w≤K):
    let h:=2*(n/4)
    let R:ℝ:=(h:ℝ)+2
    let J:ℝ:=(n:ℝ)+4
    let s:ℝ:=if sg then -1 else 1
    let v:=threePiece n h (ordinaryPhysicalStream F L) (ordinaryPhysicalStream F U) M
    |exp (-(w/R)*2)*(kac (n+1) (if rev then fun i=>v (n-i) else v)).eval (s*exp (-(w/R)))-
        (rightReference F L h J sg rev w+rightReference F U h J sg (!rev) w)|≤
      (1+K)*(rightBudget F L h+rightBudget F U h)+(∑j∈middleSlots n,|M j|):=by
  let h:=2*(n/4)
  let R:ℝ:=(h:ℝ)+2
  let J:ℝ:=(n:ℝ)+4
  let s:ℝ:=if sg then -1 else 1
  let L':=ordinaryPhysicalStream F L
  let U':=ordinaryPhysicalStream F U
  let v:=threePiece n h L' U' M
  have r0:0<R:=by dsimp only [R];positivity
  have hn':2*h≤n:=by dsimp only [h];omega
  have cap:R≤J:=by
    dsimp only [R,J]
    have f:(h:ℝ)≤n:=by exact_mod_cast (show h≤n by omega)
    linarith only [f]
  have ss:s^2=1:=by cases sg <;>norm_num [s]
  let l:=∑j∈range h,rightWeight rev w R J ((j:ℝ)+2)*(s^j*L' j)
  let m:=∑j∈middleSlots n,rightWeight rev w R J ((j:ℝ)+2)*(s^j*M j)
  let u:=∑j∈range h,rightWeight (!rev) w R J ((j:ℝ)+2)*(s^j*U' j)
  let l₀:=rightReference F L h J sg rev w
  let u₀:=rightReference F U h J sg (!rev) w
  have E:exp (-(w/R)*2)*(kac (n+1) (if rev then fun i=>v (n-i) else v)).eval (s*exp (-(w/R)))=l+m+u:=
    (right_finite_actual hn v ss rev w R).symm.trans (right_three_piece hn hn' L' U' M ss rev w R)
  have LE:|l-l₀|≤(1+K)*rightBudget F L h:=right_prefix_uniform F L gL h cap sg rev w0 wK
  have UE:|u-u₀|≤(1+K)*rightBudget F U h:=right_prefix_uniform F U gU h cap sg (!rev) w0 wK
  have ME:|m|≤∑j∈middleSlots n,|M j|:=right_middle_abs n M sg rev w0 r0
  change |exp (-(w/R)*2)*(kac (n+1) (if rev then fun i=>v (n-i) else v)).eval (s*exp (-(w/R)))-(l₀+u₀)|≤_
  rw [E]
  exact right_end_errors LE UE ME
#print axioms right_whole_compact
end KiwiLean.R033
