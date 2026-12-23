import KiwiLean.R007.SideWeights
/-! A quantitative center and Gaussian envelope for the actual untruncated
Durfee-side weights. Log-concavity contracts successive ratios by q². -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Real Filter
open scoped Topology
theorem sideRatio_pos (q:Tilt)(d:ℕ):0<sideRatio q d := div_pos (pow_pos q.property.1 _)
  (pow_pos (sub_pos.mpr (pow_lt_one₀ q.property.1.le q.property.2 (Nat.succ_ne_zero d))) _)
theorem sideRatio_contract (q:Tilt)(d:ℕ):sideRatio q (d+1)≤(q:ℝ)^2*sideRatio q d := by
  let Q:ℝ:=q
  have P:0<Q:=q.property.1
  have H:Q<1:=q.property.2
  have old:0<1-Q^(d+1):=sub_pos.mpr (pow_lt_one₀ P.le H (by omega))
  have step:Q^(d+1+1)≤Q^(d+1):=pow_le_pow_of_le_one P.le H.le (by omega)
  have D:(1-Q^(d+1))^2≤(1-Q^(d+1+1))^2:=by nlinarith
  have K:2*(d+1)+1=2+(2*d+1):=by omega
  change Q^(2*(d+1)+1)/(1-Q^(d+1+1))^2≤Q^2*(Q^(2*d+1)/(1-Q^(d+1))^2)
  rw [K,pow_add,←mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg P.le _)) (sq_pos_of_pos old) D
theorem ratios_decay (q:Tilt)(d j:ℕ):sideRatio q (d+j)≤(q:ℝ)^(2*j)*sideRatio q d := by
  induction j with
  | zero=>simp
  | succ j ih=>
    calc sideRatio q (d+(j+1))≤(q:ℝ)^2*sideRatio q (d+j) := sideRatio_contract q _
         _ ≤ (q:ℝ)^2*((q:ℝ)^(2*j)*sideRatio q d) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
         _ = _ := by rw [Nat.mul_succ,pow_add]; ring
private theorem mode_exists (q:Tilt):∃d,sideRatio q d≤1 := by
  obtain ⟨d,h⟩:=((sideRatio_tendsto_zero q).eventually_lt_const zero_lt_one).exists
  exact ⟨d,h.le⟩
def sideMode (q:Tilt):ℕ:=Nat.find (mode_exists q)
theorem mode_ratio (q:Tilt):sideRatio q (sideMode q)≤1 := Nat.find_spec (mode_exists q)
theorem before_mode (q:Tilt){d:ℕ}(h:d<sideMode q):1<sideRatio q d :=
  lt_of_not_ge (Nat.find_min (mode_exists q) h)
theorem upper_side_envelope (q:Tilt)(j:ℕ):
    sideWeight q (sideMode q+j)≤sideWeight q (sideMode q)*(q:ℝ)^(j*(j-1)) := by
  induction j with
  | zero=>simp
  | succ j ih=>
    let m:=sideMode q
    have R:sideRatio q (m+j)≤(q:ℝ)^(2*j) := by
      exact (ratios_decay q m j).trans (by have h:=mode_ratio q; change _ * sideRatio q (sideMode q) ≤ _; nlinarith [mul_nonneg (pow_nonneg q.property.1.le (2*j)) (sub_nonneg.mpr h)])
    rw [show sideMode q+(j+1)=m+j+1 by rfl,sideWeight_succ]
    calc _ ≤ (sideWeight q m*(q:ℝ)^(j*(j-1)))*(q:ℝ)^(2*j) :=
              mul_le_mul ih R (sideRatio_pos q _).le (mul_nonneg (sideWeight_pos q _).le (pow_nonneg q.property.1.le _))
         _ = _ := by
           rw [mul_assoc,←pow_add]
           have e:j*(j-1)+2*j=(j+1)*(j+1-1) := by cases j <;> simp <;> ring
           rw [e]
#print axioms sideRatio_contract
#print axioms upper_side_envelope
end KiwiLean.R007