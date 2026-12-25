import KiwiLean.R033.PhysicalNegativeResamplePrice
import KiwiLean.R033.CompactDecision
import KiwiLean.R033.RightBudgetClock
/-! An explicitly vanishing relative exceptional set on the true two
negative physical survival constraints. Both signs share their same original
coefficient vectors. There are no independent draws in this bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology
def negativeExcessiveResampleBill (F:FBM (1/2))(n J:ℕ)(d:ℝ):Set (Fin 3→DyadicWorld F):=
  {z|d≤negativeWholeResampleBill F 1 n J z ∨ d≤negativeWholeResampleBill F (-1) n J z}

theorem actual_negative_resample_exception (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)))
    (ind:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (mp:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))
    {d ε:ℝ}(dp:0<d)(ep:0<ε):
    ∀ᶠ J:ℕ in atTop,∀ᶠ n:ℕ in atTop,Even n→let h:=2*(n/4)
    ∀S:Set ℝ,S.Nonempty→IsCompact S→(∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀k:ℝ→ℝ,Continuous k→(∀t∈S,0≤k t)→
    let V:=Measure.pi fun _:Fin 3=>W
    let A:=endsEvent (physicalSecondSign F h S k) (physicalSecondSign F h S k)
    V.real (A∩negativeExcessiveResampleBill F n J d)≤ε*V.real A:=by
  obtain ⟨C,c0,means⟩:=physical_negative_resample_price F ν H H0 H2 W raw ind mp
  let V:=Measure.pi fun _:Fin 3=>W
  let c:=ε*d/4
  have cp:0<c:=div_pos (mul_pos ep dp) (by norm_num)
  have so:=Real.one_lt_sqrt_two
  have T:Tendsto (fun J:ℕ=>2*C*((sqrt 2)⁻¹)^J) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (sqrt_nonneg 2)) (inv_lt_one_of_one_lt₀ so)).const_mul (2*C)
  have R:Tendsto (fun n:ℕ=>(((2*(n/4):ℕ):ℝ)+1)) atTop atTop:=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp evenQuarter_tendsto)
  have M:Tendsto (fun n:ℕ=>3*(∫x,|x| ∂ν)/(((2*(n/4):ℕ):ℝ)+1)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop R
  filter_upwards [T.eventually (gt_mem_nhds cp)] with J Jsmall
  filter_upwards [M.eventually (gt_mem_nhds cp),eventually_ge_atTop (4:ℕ),
    (prefixCover_tendsto.comp evenQuarter_tendsto).eventually_ge_atTop J] with n middle n4 cover
  intro hn h S ne sc band k ck pk
  let A:=endsEvent (physicalSecondSign F h S k) (physicalSecondSign F h S k)
  have U:=physical_second_sign_meas F h S sc ne ck
  have ma:MeasurableSet A:=by
    change MeasurableSet ((fun z:Fin 3→DyadicWorld F=>z 0) ⁻¹' physicalSecondSign F h S k ∩
      (fun z:Fin 3→DyadicWorld F=>z 1) ⁻¹' physicalSecondSign F h S k)
    exact (U.preimage (measurable_pi_apply (0:Fin 3))).inter (U.preimage (measurable_pi_apply (1:Fin 3)))
  have each(s:ℝ)(sg:s^2=1):V.real (A∩{z|d≤negativeWholeResampleBill F s n J z})≤(ε/2)*V.real A:=by
    obtain ⟨int,cost⟩:=means sg hn n4 J cover S ne sc band k ck pk
    have nf(z:Fin 3→DyadicWorld F):0≤negativeWholeResampleBill F s n J z:=
      add_nonneg (add_nonneg (physicalResampleBill_nonneg ..) (physicalResampleBill_nonneg ..))
        (div_nonneg (sum_nonneg (fun _ _=>abs_nonneg _)) (sqrt_nonneg _))
    have mg:=conditional_markov_real V ma nf int dp
    by_cases q:0<V.real A
    · apply (div_le_iff₀ q).mp
      apply mg.trans
      apply (div_le_iff₀ dp).mpr
      exact cost.trans (by dsimp only [c] at Jsmall middle;linarith only [Jsmall,middle])
    · have eq:V.real A=0:=le_antisymm (le_of_not_gt q) measureReal_nonneg
      exact (measureReal_mono (Set.inter_subset_left ..)).trans_eq (by rw [eq,mul_zero])
  have incl:A∩negativeExcessiveResampleBill F n J d⊆(A∩{z|d≤negativeWholeResampleBill F 1 n J z})∪
        (A∩{z|d≤negativeWholeResampleBill F (-1) n J z}):=by
    rintro z ⟨az,hz⟩;rcases hz with hp|hm
    · exact Or.inl ⟨az,hp⟩
    · exact Or.inr ⟨az,hm⟩
  exact (measureReal_mono (μ:=V) incl).trans ((measureReal_union_le ..).trans
    ((add_le_add (each 1 (by norm_num)) (each (-1) (by norm_num))).trans_eq (by ring)))

#print axioms actual_negative_resample_exception
end KiwiLean.R033
