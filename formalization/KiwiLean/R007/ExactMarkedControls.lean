import KiwiLean.R007.ExactMarkedPhysicalScales
import KiwiLean.R007.ExactMarkedWidthEnvelope
/-! All arc inputs are computed, rather than assumed, for the actual
terminal rows on any positive macroscopic interval of nonzero width. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology Interval

theorem physical_mark_energy (M:ℝ)(mp:0<M)(L w:ℕ)(f:ℝ→ℝ){b C:ℝ}(high:knot M L w≤b)
    (bound:∀x∈Icc (0:ℝ) b,|f x|≤C):
    (∑i:Fin w,scalarRecord M L f i^2)≤b*C^2:=by
  have K:(w:ℝ)/M≤b:=by
    apply le_trans _ high;unfold knot;apply div_le_div_of_nonneg_right _ mp.le
    linarith only[(Nat.cast_nonneg L:0≤(L:ℝ))]
  calc
    _ ≤ ∑_i:Fin w,C^2/M :=by
      apply sum_le_sum;intro i _
      have h:knot M L (i.val+1)∈Icc 0 b:=by
        constructor
        · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) mp.le
        · apply le_trans _ high
          unfold knot
          exact div_le_div_of_nonneg_right (add_le_add_right (by exact_mod_cast i.isLt:((i.val+1:ℕ):ℝ)≤(w:ℝ)) _) mp.le
      rw [scalarRecord,div_pow,sq_sqrt mp.le]
      exact div_le_div_of_nonneg_right ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (bound _ h) 2)) mp.le
    _=(w:ℝ)/M*C^2:=by simp;ring
    _≤b*C^2:=mul_le_mul_of_nonneg_right K (sq_nonneg _)

theorem true_marked_controls {a b:ℝ}(ap:0<a)(ab:a<b)(M:ℕ→ℝ)(P:∀k,0<M k)(large:Tendsto M atTop atTop)
    (L w n:ℕ→ℕ)(left:Tendsto (fun k=>knot (M k) (L k) 0) atTop (𝓝 a))
    (right:Tendsto (fun k=>knot (M k) (L k) (w k)) atTop (𝓝 b))
    (f g:ℝ→ℝ)(fc:Continuous f):
    let p:=fun k=>@rawRates (w k) (M k) (P k) (L k)
    let N:=fun k=>w k/2
    ∃ c B ρ K:ℝ,0<c ∧ 0<B ∧ 0<ρ ∧ 0<K ∧ ∀ᶠ k in atTop,
     1≤M k ∧ 1≤N k ∧ c*M k≤(N k:ℝ) ∧ (N k:ℝ)≤B*M k ∧
     ∀t:ℝ,|t|≤Real.pi→‖mixedIntegrand ((blockLaw (p k)).prod (blockLaw (p k))) (combinedArea (L k+1))
      (combinedMark (p k) (scalarRecord (M k) (L k) f) (scalarRecord (M k) (L k) g)) (n k) t‖
      ≤K*exp (-ρ*(N k:ℝ)*min 1 (((N k:ℝ)*|t|/2)^2)):=by
  intro p N
  let r:=(b-a)/2
  have rp:0<r:=half_pos (sub_pos.mpr ab)
  let c:=r/2
  let B:=r+1
  let ρ:=exp (-(b+1))
  have cp:0<c:=half_pos rp
  have bp:0<B:=by dsimp[B];linarith
  obtain ⟨x,_,bound⟩:=isCompact_Icc.exists_isMaxOn (show (Icc 0 (b+1)).Nonempty from ⟨0,le_rfl,by linarith⟩) fc.abs.continuousOn
  let C:=|f x|
  have H:=true_even_width M P large L w left right
  have low:∀ᶠ k in atTop,c≤(N k:ℝ)/M k:=H.eventually (Ici_mem_nhds (half_lt_self rp))
  have high:∀ᶠ k in atTop,(N k:ℝ)/M k≤B:=H.eventually (Iic_mem_nhds (lt_add_one r))
  have endp:=right.eventually (Iic_mem_nhds (lt_add_one b))
  refine ⟨c,B,ρ/64,exp ((ρ/8)*((b+1)*C^2)),cp,bp,by exact div_pos (exp_pos _) (by norm_num),exp_pos _,?_⟩
  filter_upwards [large.eventually_ge_atTop 1,(large.const_mul_atTop cp).eventually_ge_atTop 1,low,high,endp] with k mk ck lk hk ek
  have lo:c*M k≤(N k:ℝ):=(le_div_iff₀ (P k)).mp lk
  have hi:(N k:ℝ)≤B*M k:=(div_le_iff₀ (P k)).mp hk
  have np:1≤N k:=by exact_mod_cast ck.trans lo
  refine ⟨mk,np,lo,hi,?_⟩
  intro t ht
  apply whole_width_marked_upper (show 2*N k≤w k by dsimp[N];omega) _ _ np _ (fun i=>geomSuccess_ne_zero _ _) (exp_pos _).le _ _ _
    (physical_mark_energy (M k) (P k) (L k) (w k) f ek (fun y hy=>bound hy)) t ht
  intro i
  have E:knot (M k) (L k) (i.val+1)≤b+1:=by
    apply le_trans _ ek;unfold knot
    exact div_le_div_of_nonneg_right (add_le_add_right (by exact_mod_cast i.isLt:((i.val+1:ℕ):ℝ)≤(w k:ℝ)) _) (P k).le
  change exp (-(b+1))≤1-((rawRates (M k) (P k) (L k) i):ℝ)
  rw [rawRates,boltzmann_success_as_exp]
  simp only [expSuccess,sub_sub_cancel]
  apply exp_le_exp.mpr;apply neg_le_neg
  unfold knot at E;norm_cast at E ⊢


#print axioms true_marked_controls
end KiwiLean.R007.BlockFourier.MacroBridge
