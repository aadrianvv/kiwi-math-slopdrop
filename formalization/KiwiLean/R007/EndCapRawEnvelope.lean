import KiwiLean.R007.ShellGeometry
import Mathlib.Analysis.SpecialFunctions.Exp
/-! On every time inside the two cuts, independently replacing both
boundary scalars costs one decaying end envelope. The bound is pointwise
for all (not just typical) coordinate records. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set
def capPredict {κ:Type} (T r t:ℝ) (x:(κ⊕Bool)→ℝ):ℝ:=
  exp (-(t-r)/2)*x (.inr false)+exp (-((T-r)-t)/2)*x (.inr true)
def capRadius {κ:Type} (x:(κ⊕Bool)→ℝ):ℝ:=4+|x (.inr false)|+|x (.inr true)|
theorem cap_replace_bound {κ:Type} (T r t:ℝ) (x y:(κ⊕Bool)→ℝ)
    (yl:|y (.inr false)|≤2) (yr:|y (.inr true)|≤2):
    capPredict T r t y-capPredict T r t x ≤
      exp (r/2)*capRadius x*exp (-(1/2)*endDepth T t) := by
  let dl:=exp (-(t-r)/2)
  let dr:=exp (-((T-r)-t)/2)
  let w:=exp (r/2)*exp (-(1/2)*endDepth T t)
  have lb:dl≤w:=by
    dsimp [dl,w];rw [←exp_add];exact exp_le_exp.mpr (by unfold endDepth;linarith [min_le_left t (T-t)])
  have rb:dr≤w:=by
    dsimp [dr,w];rw [←exp_add];exact exp_le_exp.mpr (by unfold endDepth;linarith [min_le_right t (T-t)])
  have term (a b s:ℝ) (sp:0≤s) (sw:s≤w) (ab:|a|≤2):
      s*(a-b)≤w*(2+|b|) := by
    exact (mul_le_mul_of_nonneg_left (by linarith [le_abs_self a,neg_abs_le b] : a-b≤2+|b|) sp).trans
      (mul_le_mul_of_nonneg_right sw (by positivity))
  have L:=term (y (.inr false)) (x (.inr false)) dl (exp_pos _).le lb yl
  have R:=term (y (.inr true)) (x (.inr true)) dr (exp_pos _).le rb yr
  change dl*y (.inr false)+dr*y (.inr true)-(dl*x (.inr false)+dr*x (.inr true))≤_
  calc
    _ = dl*(y (.inr false)-x (.inr false))+dr*(y (.inr true)-x (.inr true)) := by ring
    _ ≤ w*(2+|x (.inr false)|)+w*(2+|x (.inr true)|) := add_le_add L R
    _ = _ := by dsimp [w,capRadius];ring
#print axioms cap_replace_bound
end KiwiLean.R007.Gaussian
