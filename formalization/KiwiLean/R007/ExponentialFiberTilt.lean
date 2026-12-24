import KiwiLean.R007.MarkFiberMass
import KiwiLean.R007.SideModeLocation
import KiwiLean.R007.TerminalAtom
/-! Safe small-side control for the ORIGINAL size event uniformly
over every side and every temperature. Double the temperature of the
actual geometric wing and compare atoms on the exact integer fiber. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set KiwiLean.R007.BlockFourier KiwiLean.R007.Switch
open scoped ENNReal Topology

theorem exact_fiber_price (q:Tilt)(n d:ℕ):
   (pairLaw q d).real (sizeFiber n d)=(Nat.card (Fiber n d):ℝ)*fiberAtom q n d:=by
  let E: {v:Fiber n d // True}≃Fiber n d:=⟨Subtype.val,fun v=>⟨v,trivial⟩,fun _=>rfl,fun _=>rfl⟩
  have B:eventAt n d (fun _=>True)=sizeFiber n d:=by
    ext x;constructor
    · rintro ⟨v,rfl⟩;exact v.val.property
    · intro h;exact ⟨⟨⟨x,h⟩,trivial⟩,rfl⟩
  rw [←B,eventAt_mass,Nat.card_congr E]

theorem doubled_factor (q q':Tilt) (sq:(q:ℝ)=(q':ℝ)^2) (d:ℕ):
    sideFactor q d≤(2:ℝ)^d*sideFactor q' d:=by
  have el (j:Fin d):1-(q:ℝ)^(j.val+1)≤2*(1-(q':ℝ)^(j.val+1)):=by
    have H:(q':ℝ)^(j.val+1)≤1:=pow_le_one₀ q'.property.1.le q'.property.2.le
    rw [sq,pow_right_comm]
    nlinarith only [sq_nonneg (1-(q':ℝ)^(j.val+1))]
  unfold sideFactor
  calc _≤∏j:Fin d,2*(1-(q':ℝ)^(j.val+1)):=Finset.prod_le_prod₀ (fun j _=>sub_nonneg.mpr (pow_le_one₀ q.property.1.le q.property.2.le)) (fun j _=>el j)
       _=_:=by rw [Finset.prod_mul_distrib];simp

theorem true_small_side_tilt (M:ℝ)(P:0<M)(n d:ℕ):
    (pairLaw (boltzTilt M P) d).real (sizeFiber n d)≤
      exp (2*(d:ℝ)*log 2-((n-d^2:ℕ):ℝ)/(2*M)):=by
  let q:=boltzTilt M P
  let s:=boltzTilt (2*M) (by positivity)
  have sq:(q:ℝ)=(s:ℝ)^2:=by
    change exp (-1/M)=(exp (-1/(2*M)))^2
    rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  have L:=doubled_factor q s sq d
  have F:(fiberAtom q n d)≤(((2:ℝ)^d)^2*((s:ℝ)^(n-d^2)))*fiberAtom s n d:=by
    unfold fiberAtom
    rw [sq,pow_right_comm (s:ℝ) 2 (n-d^2)]
    calc _≤((2:ℝ)^d*sideFactor s d)^2*((s:ℝ)^(n-d^2))^2:=mul_le_mul_of_nonneg_right
             (pow_le_pow_left₀ (sideFactor_pos _ _).le L 2) (sq_nonneg _)
         _=_:=by ring
  have G:=mul_le_mul_of_nonneg_left F (show 0≤(Nat.card (Fiber n d):ℝ) from Nat.cast_nonneg _)
  have bound:(pairLaw q d).real (sizeFiber n d)≤(((2:ℝ)^d)^2*(s:ℝ)^(n-d^2))*(pairLaw s d).real (sizeFiber n d):=by
    rw [exact_fiber_price,exact_fiber_price]
    exact G.trans_eq (by ring)
  apply (bound.trans (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (pow_nonneg s.property.1.le _)) measureReal_le_one)).trans_eq
  have H:(s:ℝ)^(n-d^2)=exp (-((n-d^2:ℕ):ℝ)/(2*M)):=expTilt_pow (2*M) (by positivity) (n-d^2)
  have D:((2:ℝ)^d)^2=exp (2*(d:ℝ)*log 2):=by
    calc _=(exp (log (2:ℝ))^d)^2:=by rw [Real.exp_log (by norm_num : (0:ℝ)<2)]
         _=_:=by rw [←Real.exp_nat_mul,←Real.exp_nat_mul];congr 1;push_cast;ring
  rw [H,D,←Real.exp_add];congr 1;ring

#print axioms true_small_side_tilt
end KiwiLean.R007.SideCLT
