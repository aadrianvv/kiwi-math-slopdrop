import KiwiLean.R007.ExactMacroPhysicalCovariance
import KiwiLean.R007.PaddedSideCenter
/-! An incoming signed area target with a bounded genuine early
record is eventually a nonnegative lattice target, and its physical
normalization is computed without a parity subsequence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology

theorem late_mean_diverges {a b:ℝ}(ap:0<a)(ab:a<b)(M:ℕ→ℝ)(P:∀k,0<M k)(large:Tendsto M atTop atTop)
    (L w:ℕ→ℕ)(left:Tendsto (fun k=>knot (M k) (L k) 0) atTop (𝓝 a))
    (right:Tendsto (fun k=>knot (M k) (L k) (w k)) atTop (𝓝 b)):
    Tendsto (fun k=>chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))/(M k*sqrt (M k))) atTop atTop:=by
  let c:=a/2;let d:=(b-a)/2;let ρ:=exp (-(b+1))
  have cp:0<c:=half_pos ap
  have dp:0<d:=half_pos (sub_pos.mpr ab)
  have rp:0<ρ:=exp_pos _
  have W:Tendsto (fun k=>(w k:ℝ)/M k) atTop (𝓝 (b-a)):=by
    apply (right.sub left).congr;intro k;unfold knot;push_cast;ring
  have lo:=left.eventually (Ici_mem_nhds (half_lt_self ap))
  have hi:=right.eventually (Iic_mem_nhds (lt_add_one b))
  have wh:=W.eventually (Ici_mem_nhds (half_lt_self (sub_pos.mpr ab)))
  apply tendsto_atTop_mono' atTop _ ((tendsto_sqrt_atTop.comp large).const_mul_atTop (mul_pos (mul_pos dp cp) rp))
  filter_upwards [lo,hi,wh] with k lk hk wk
  let p:=@rawRates (w k) (M k) (P k) (L k)
  have y(i:Fin (w k)): ρ≤geoMean (p i):=by
    have pos:0<(p i:ℝ):=geoP_pos _ (geomSuccess_ne_zero _ _)
    have h: ρ≤1-(p i:ℝ):=by
      change exp (-(b+1)) ≤ 1 - ((geomSuccess (boltzTilt (M k) (P k)) (L k+i.val)):ℝ)
      rw [boltzmann_success_as_exp]
      simp only [expSuccess,sub_sub_cancel]
      apply exp_le_exp.mpr;apply neg_le_neg;apply le_trans _ hk
      unfold knot;apply div_le_div_of_nonneg_right _ (P k).le
      push_cast;have I:((i.val:ℝ)+1)≤w k:=by exact_mod_cast i.isLt
      linarith only[I]
    unfold geoMean;apply (le_div_iff₀ pos).mpr;exact (mul_le_of_le_one_right rp.le (p i).property.2).trans h
  have x(i:Fin (w k)):c*M k≤((L k+1:ℕ):ℝ)+i.val:=by
    have m:c*M k≤(L k:ℝ):=(le_div_iff₀ (P k)).mp (by simpa only[knot,Nat.cast_zero,add_zero] using lk)
    push_cast;linarith only[m,(Nat.cast_nonneg i.val:0≤(i.val:ℝ))]
  have m:(w k:ℝ)*(c*M k*ρ)≤chargeMean (L k+1) p:=by
    calc _=∑_i:Fin (w k),c*M k*ρ:=by simp
         _≤_:=sum_le_sum (fun i _=>mul_le_mul (x i) (y i) rp.le (by positivity))
  have wt:d*M k≤(w k:ℝ):=(le_div_iff₀ (P k)).mp wk
  apply (le_div_iff₀ (mul_pos (P k) (sqrt_pos.mpr (P k)))).mpr
  calc d*c*ρ*sqrt (M k)*(M k*sqrt (M k))=d*c*ρ*M k*(sqrt (M k))^2:=by ring
       _=(d*M k)*(c*M k*ρ):=by rw [Real.sq_sqrt (P k).le];ring
       _≤_ := (mul_le_mul_of_nonneg_right wt (mul_nonneg (mul_nonneg cp.le (P k).le) rp.le)).trans m

def baseArea {L:ℕ}(w:ℕ)(x:ArrayPair L):ℕ:=(L+w)^2+(arrayMass x.1+arrayMass x.2)
def earlyAreaMark (M:ℝ)(P:0<M)(L:ℕ)(x:ArrayPair L):ℝ:=
  ((arrayMass x.1:ℝ)+arrayMass x.2-2*chargeMean 1 (@rawRates L M P 0))/(M*sqrt M)

theorem signed_incoming_identity (M:ℝ)(P:0<M)(n L w:ℕ)(x:ArrayPair L):
    (2*chargeMean (L+1) (@rawRates w M P L)-((n:ℝ)-(baseArea w x:ℝ)))/(M*sqrt M)=
     (SideCLT.targetArea M (L+w)-(n:ℝ))/(M*sqrt M)+earlyAreaMark M P L x:=by
  have H:=SideCLT.addition_mean (boltzTilt M P) 0 L w
  simp only [Nat.zero_add] at H
  rw [SideCLT.target_true M P (L+w),H]
  unfold earlyAreaMark rawRates
  simp only [baseArea,Nat.cast_add,Nat.cast_pow,Nat.zero_add]
  ring

theorem physical_incoming_target {a u v:ℝ}(ap:0<a)(ab:a<SideCLT.b)(L w:ℕ→ℕ)(x:∀k,ArrayPair (L k))
    (cut:Tendsto (fun k=>knot (SideCLT.temperature k) (L k) 0) atTop (𝓝 a))
    (side:Tendsto (fun k=>SideCLT.loc (SideCLT.temperature k) (L k+w k)) atTop (𝓝 u))
    (early:Tendsto (fun k=>earlyAreaMark (SideCLT.temperature k) (SideCLT.temperature_pos k) (L k) (x k)) atTop (𝓝 v)):
    let M:=SideCLT.temperature;let P:=SideCLT.temperature_pos
    (∀ᶠ k in atTop,baseArea (w k) (x k)≤k) ∧ Tendsto
    (fun k=>(2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))-((k-baseArea (w k) (x k):ℕ):ℝ))/(M k*sqrt (M k)))
    atTop (𝓝 ((4*SideCLT.b)*u+v)):=by
  intro M P
  have U:=SideCLT.macroscopic_side_of_loc M P SideCLT.temperature_large _ side
  have R:Tendsto (fun k=>knot (M k) (L k) (w k)) atTop (𝓝 SideCLT.b):=by simpa only[knot,Nat.cast_add] using U
  have mean:=late_mean_diverges ap ab M P SideCLT.temperature_large L w cut R
  have centered:Tendsto (fun k=>(2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))-((k:ℝ)-(baseArea (w k) (x k):ℝ)))/(M k*sqrt (M k))) atTop (𝓝 ((4*SideCLT.b)*u+v)):=by
    have S:=(SideCLT.actual_integer_saddle (fun k=>L k+w k) side).neg
    rw [neg_mul,neg_neg] at S
    apply (S.add early).congr
    intro k;rw[signed_incoming_identity]
    ring
  have signal:Tendsto (fun k=>2*(chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))/(M k*sqrt (M k)))) atTop atTop:=mean.const_mul_atTop (by norm_num)
  have feas:∀ᶠ k in atTop,baseArea (w k) (x k)≤k:=by
    filter_upwards [signal.eventually_gt_atTop ((4*SideCLT.b)*u+v+1),centered.eventually (Iic_mem_nhds (lt_add_one _))] with k hk ck
    by_contra! no
    have lt:(k:ℝ)<(baseArea (w k) (x k):ℝ):=by exact_mod_cast no
    have rhs:=div_lt_div_of_pos_right (show 2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))<
      2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))-((k:ℝ)-(baseArea (w k) (x k):ℝ)) by linarith) (mul_pos (P k) (sqrt_pos.mpr (P k)))
    rw[mul_div_assoc] at rhs
    linarith only [hk,ck,rhs]
  refine ⟨feas,centered.congr' ?_⟩
  filter_upwards [feas] with k hk;rw[Nat.cast_sub hk]

#print axioms late_mean_diverges
#print axioms physical_incoming_target
end KiwiLean.R007.BlockFourier.MacroBridge
