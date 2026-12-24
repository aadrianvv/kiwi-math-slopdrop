import KiwiLean.R033.MaximalPath
/-! An elementary pathwise fourth-power maximal inequality for the Kac
group couplings. The corrective term is predictable and centered for
independent mean-zero increments. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
def bet4 (u:ℕ→ℝ) (i:ℕ):ℝ:=(runAbs u i)^3*direction (pref u i)
theorem fourth_young (a b:ℝ) (a0:0≤a) (b0:0≤b):4*a^3*b≤3*a^4+b^4:=by
  nlinarith only [mul_nonneg (sq_nonneg (b-a)) (show 0≤b^2+2*a*b+3*a^2 by positivity)]
theorem maximal_four_step (u:ℕ→ℝ) (n:ℕ):
    3*(runAbs u n)^4≤4*(runAbs u n)^3*|pref u n|-4*∑i∈range n,bet4 u i*u i:=by
  induction n with
  | zero=>simp [runAbs,pref]
  | succ n ih=>
    have hM:=runAbs_nonneg u n
    have convex:|pref u n|+direction (pref u n)*u n≤|pref u (n+1)|:=by
      rw [pref_succ];exact direction_slope _ _
    have gain:=mul_le_mul_of_nonneg_left convex (pow_nonneg hM 3)
    rw [runAbs,sum_range_succ]
    unfold bet4 at *
    rcases le_total |pref u (n+1)| (runAbs u n) with small|large
    · rw [max_eq_left small];nlinarith only [ih,gain]
    · rw [max_eq_right large]
      nlinarith only [ih,gain,fourth_young _ _ hM (abs_nonneg (pref u (n+1)))]
theorem maximal_four_path (u:ℕ→ℝ) (n:ℕ):
    (runAbs u n)^4≤16*(pref u n)^4-4*∑i∈range n,bet4 u i*u i:=by
  have p:=maximal_four_step u n
  have Y:=fourth_young (runAbs u n) (2*|pref u n|) (runAbs_nonneg u n) (by positivity)
  have eq:(|pref u n|)^4=(pref u n)^4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  nlinarith only [p,Y,eq,pow_nonneg (runAbs_nonneg u n) 4,pow_nonneg (abs_nonneg (pref u n)) 4]
#print axioms maximal_four_path
end KiwiLean.R033
