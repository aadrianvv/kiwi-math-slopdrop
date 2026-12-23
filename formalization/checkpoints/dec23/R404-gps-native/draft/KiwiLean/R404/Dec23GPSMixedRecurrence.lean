import KiwiLean.R404.Dec23GPSMixedEnergy
import KiwiLean.R404.Dec23GPSTwoPowerBootstrap

/-! The physical finite three-zone fee with only a *fixed inner*
unmarked sharp arm bound plus a coarser all-inner-radii exponent. -/
noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

theorem mixed_normalized (event:ℕ→ℕ→Set Config)
    (dom:∀{S T:ℕ},1≤S→S+1<T→∀w,wildcard 0 S T w (fun _=>false)→w∈event S T)
    (c d A:ℝ) (p q:Bias) (fee:finiteFee p q) (c1:1≤c) (cd:c≤d) (gain:d*d<4*c) (A0:1≤A)
    (coef:25*d^8≤A) (short:d^5≤2*A)
    (static:∀i j,i+5<j→(siteLaw p).real (event (4*2^i) (2^(j-3)))≤A*((rowBase c d i)^i/(rowBase c d i)^j))
    (J:ℕ) (small:q.val*(4/d)^J*(2*A)^3≤4*c/(d*d)-1):
    ∀j≤J,∀i,normRow c d p q i j≤2*A:=by
  have cp:0<c:=zero_lt_one.trans_le c1
  have dp:0<d:=cp.trans_le cd
  have gp:1<4*c/(d*d):=(one_lt_div (mul_pos dp dp)).mpr gain
  have bg (i:ℕ):4*c/(d*d)≤rowGamma c d i:=by
    have B:=rowBase_bounds c1 cd i
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (zero_lt_one.trans_le B.1) dp) (mul_le_mul_of_nonneg_right B.2 dp.le)
  have beta:1≤4/d:=by apply (le_div_iff₀ dp).mpr;have H:=mul_le_mul_of_nonneg_left cd (show (0:ℝ)≤4 by norm_num);nlinarith only [gain,H,dp]
  refine GPSArms.two_power_bootstrap (normRow c d p q) (fun _ _=>zero_le_one.trans (le_max_left _ _))
    q.property.1 (zero_lt_one.trans_le A0) beta (sub_pos.mpr gp) (fun i=>rowBase c d i/c) (rowGamma c d)
    (fun i=>div_pos (zero_lt_one.trans_le (rowBase_bounds c1 cd i).1) cp) (fun i=>gp.trans_le (bg i))
    (fun i=>?_) (fun i=>sub_le_sub_right (bg i) 1) J small (fun i j near=>?_) ?_
  · have rp:0<rowBase c d i:=zero_lt_one.trans_le (rowBase_bounds c1 cd i).1
    unfold rowGamma;field_simp
  · exact (normalized_short _ (rowBase_bounds c1 cd i).1 _ _ near).trans ((pow_le_pow_left₀ (zero_lt_one.trans_le (rowBase_bounds c1 cd i).1).le (rowBase_bounds c1 cd i).2 5).trans short)
  · exact fun i j h=>mixed_recurrence event dom c d A p q fee c1 cd A0 coef i j h (static i j h)

#print axioms mixed_normalized
end KiwiLean.R404.Triangular.GPSLocal
