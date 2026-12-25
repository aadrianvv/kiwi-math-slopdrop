import KiwiLean.R007.ExactTruePairAreaMarks
/-! Genuine changing integer targets along ANY cofinal size subsequence.
This is needed for compact-uniform convergence on the *actually realizable*
early records, which need not extend to an array at every skipped size. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology
theorem cofinal_incoming_target (size:ℕ→ℕ)(sc:Tendsto size atTop atTop) {a u v:ℝ}(ap:0<a)(ab:a<SideCLT.b)(L w:ℕ→ℕ)(x:∀k,ArrayPair (L k))
    (cut:Tendsto (fun k=>knot (SideCLT.temperature (size k)) (L k) 0) atTop (𝓝 a))
    (side:Tendsto (fun k=>SideCLT.loc (SideCLT.temperature (size k)) (L k+w k)) atTop (𝓝 u))
    (early:Tendsto (fun k=>earlyAreaMark (SideCLT.temperature (size k)) (SideCLT.temperature_pos (size k)) (L k) (x k)) atTop (𝓝 v)):
    let M:=fun k=>SideCLT.temperature (size k);let P:=fun k=>SideCLT.temperature_pos (size k)
    (∀ᶠ k in atTop,baseArea (w k) (x k)≤size k) ∧ Tendsto
    (fun k=>(2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))-((size k-baseArea (w k) (x k):ℕ):ℝ))/(M k*sqrt (M k)))
    atTop (𝓝 ((4*SideCLT.b)*u+v)):=by
  intro M P
  have U:=SideCLT.macroscopic_side_of_loc M P (SideCLT.temperature_large.comp sc) _ side
  have R:Tendsto (fun k=>knot (M k) (L k) (w k)) atTop (𝓝 SideCLT.b):=by simpa only[knot,Nat.cast_add] using U
  have mean:=late_mean_diverges ap ab M P (SideCLT.temperature_large.comp sc) L w cut R
  have centered:Tendsto (fun k=>(2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))-((size k:ℝ)-(baseArea (w k) (x k):ℝ)))/(M k*sqrt (M k))) atTop (𝓝 ((4*SideCLT.b)*u+v)):=by
    have B:Tendsto (fun k=>((size k:ℝ)-SideCLT.targetArea (M k) (L k+w k))/(M k*sqrt (M k))) atTop (𝓝 (-(4*SideCLT.b)*u)):=by
      apply (SideCLT.physical_saddle_shift M P (SideCLT.temperature_large.comp sc) _ side).congr'
      filter_upwards [sc.eventually (eventually_ge_atTop 1)] with k hk
      change ((SideCLT.temperature (size k))^2*SideCLT.continuumArea SideCLT.b-_)/_=_
      rw [SideCLT.temperature_size (size k) hk]
    have S:=B.neg
    rw [neg_mul,neg_neg] at S
    apply (S.add early).congr
    intro k;rw[signed_incoming_identity]
    ring
  have signal:Tendsto (fun k=>2*(chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))/(M k*sqrt (M k)))) atTop atTop:=mean.const_mul_atTop (by norm_num)
  have feas:∀ᶠ k in atTop,baseArea (w k) (x k)≤size k:=by
    filter_upwards [signal.eventually_gt_atTop ((4*SideCLT.b)*u+v+1),centered.eventually (Iic_mem_nhds (lt_add_one _))] with k hk ck
    by_contra! no
    have lt:(size k:ℝ)<(baseArea (w k) (x k):ℝ):=by exact_mod_cast no
    have rhs:=div_lt_div_of_pos_right (show 2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))<
      2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))-((size k:ℝ)-(baseArea (w k) (x k):ℝ)) by linarith) (mul_pos (P k) (sqrt_pos.mpr (P k)))
    rw[mul_div_assoc] at rhs
    linarith only [hk,ck,rhs]
  refine ⟨feas,centered.congr' ?_⟩
  filter_upwards [feas] with k hk;rw[Nat.cast_sub hk]


structure CofinalIncoming (a:ℝ)(size:ℕ→ℕ) where
  L:ℕ→ℕ
  w:ℕ→ℕ
  low:∀k,ArrayPair (L k)
  u:ℝ
  v:ℝ
  cut:Tendsto (fun k=>knot (SideCLT.temperature (size k)) (L k) 0) atTop (𝓝 a)
  side:Tendsto (fun k=>SideCLT.loc (SideCLT.temperature (size k)) (L k+w k)) atTop (𝓝 u)
  early:Tendsto (fun k=>earlyAreaMark (SideCLT.temperature (size k)) (SideCLT.temperature_pos (size k)) (L k) (low k)) atTop (𝓝 v)
namespace CofinalIncoming
variable {a:ℝ}{size:ℕ→ℕ}
def seq (x:CofinalIncoming a size)(sc:Tendsto size atTop atTop)(ap:0<a)(ab:a<SideCLT.b):
    AreaMarkSequence (fun k=>SideCLT.temperature (size k)) (fun k=>SideCLT.temperature_pos (size k)) where
  a:=a
  b:=SideCLT.b
  ap:=ap
  ab:=ab
  L:=x.L
  w:=x.w
  n:=fun k=>size k-baseArea (x.w k) (x.low k)
  ξ:=(4*SideCLT.b)*x.u+x.v
  left:=x.cut
  right:=by
    simpa only[knot,Nat.cast_add,Function.comp_apply] using
      SideCLT.macroscopic_side_of_loc (fun k=>SideCLT.temperature (size k)) (fun k=>SideCLT.temperature_pos (size k)) (SideCLT.temperature_large.comp sc) (fun k=>x.L k+x.w k) x.side
  target:=(cofinal_incoming_target size sc ap ab x.L x.w x.low x.cut x.side x.early).2
theorem pin_eventually (x:CofinalIncoming a size)(sc:Tendsto size atTop atTop)(p:0<a)(ab:a<SideCLT.b):
    ∀ᶠ k in atTop,lateFiber (w:=x.w k) (size k) (x.low k)=(x.seq sc p ab).pin k:=by
  filter_upwards [(cofinal_incoming_target size sc p ab x.L x.w x.low x.cut x.side x.early).1] with k hk
  exact true_late_fiber (x.low k) hk
end CofinalIncoming
#print axioms cofinal_incoming_target
#print axioms CofinalIncoming.seq
end KiwiLean.R007.BlockFourier.MacroBridge

