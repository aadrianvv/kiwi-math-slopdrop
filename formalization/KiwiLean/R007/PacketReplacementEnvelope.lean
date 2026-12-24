import KiwiLean.R007.PacketCoordinates
/-! Changing the local raw sheet inside [a,b] of length at most one
changes all tests *outside* its containing unit s..s+1 by an exponential
bump controlled by two exported coordinates, independently of grid size. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Real

def packetRadius {ι κ:Type} (x:(κ⊕(ι⊕Bool))→ℝ):ℝ :=
  |x (.inr (.inr false))|+|x (.inr (.inr true))|+2

theorem packet_replace_bound {ι κ:Type} (t:ι→ℝ) (i:ι) {s a b:ℝ} (sa:s≤a) (ab:a≤b) (bs:b≤s+1)
    (x x':(κ⊕(ι⊕Bool))→ℝ) (L:|x' (.inr (.inr false))|≤2) (R:|x' (.inr (.inr true))|≤2)
    (outside:t i∉Icc s (s+1)) :
    packetPredict t a b i x'-packetPredict t a b i x ≤
      (exp (1/2)*packetRadius x)*exp (-(1/2)*|t i-s|) := by
  have rp:0≤packetRadius x:=by dsimp [packetRadius]; positivity
  have expo {r:ℝ} (hr:r≥|t i-s|-1):
      exp (-r/2)≤exp (1/2)*exp (-(1/2)*|t i-s|) := by
    rw [←exp_add];exact exp_le_exp.mpr (by linarith)
  have scalar {v w:ℝ} (sc:0≤v) (up:v≤exp (1/2)*exp (-(1/2)*|t i-s|)) (c:w≤packetRadius x):
      v*w≤(exp (1/2)*packetRadius x)*exp (-(1/2)*|t i-s|) :=
    ((mul_le_mul_of_nonneg_left c sc).trans (mul_le_mul_of_nonneg_right up rp)).trans_eq (by ring)
  rcases not_and_or.mp outside with h|h
  · have st:=lt_of_not_ge h
    have H:t i≤a:=st.le.trans sa
    simp only [packetPredict,ite_eq_left H,←mul_sub]
    apply scalar (exp_pos _).le (expo ?_) ?_
    · rw [abs_of_nonpos (sub_nonpos.mpr st.le)];linarith
    · dsimp [packetRadius];linarith only [(le_abs_self (x' (.inr (.inr false)))).trans L,neg_abs_le (x (.inr (.inr false))),abs_nonneg (x (.inr (.inr true)))]
  · have st:=lt_of_not_ge h
    have H:b≤t i:=bs.trans st.le
    have na:¬t i≤a:=((ab.trans bs).trans_lt st).not_ge
    simp only [packetPredict,ite_eq_right na,ite_eq_left H,←mul_sub]
    apply scalar (exp_pos _).le (expo ?_) ?_
    · rw [abs_of_nonneg (by linarith : 0≤t i-s)];linarith
    · dsimp [packetRadius];linarith only [(le_abs_self (x' (.inr (.inr true)))).trans R,neg_abs_le (x (.inr (.inr true))),abs_nonneg (x (.inr (.inr false)))]
#print axioms packet_replace_bound
end KiwiLean.R007.Gaussian
