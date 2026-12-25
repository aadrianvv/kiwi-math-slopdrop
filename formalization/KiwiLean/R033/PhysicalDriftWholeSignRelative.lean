import KiwiLean.R033.PhysicalDriftWholeRelative
/-! Same true raw coefficient sample under either sign orientation, with
unchanged conditional row prices and no symmetry hypothesis on the iid law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

theorem scalar_pref_abs (u:ℕ→ℝ)(k:ℕ){s:ℝ}(sg:s^2=1):
    |pref (fun j=>s*u j) k|=|pref u k|:=by
  simp only [pref,←Finset.mul_sum,abs_mul]
  have h:|s|=1:=by rcases sq_eq_one_iff.mp sg with e|e <;>simp [e]
  rw [h,one_mul]

theorem scalar_whole_middle (n h:ℕ)(v:ℕ→ℝ){s:ℝ}(sg:s^2=1):
    wholeMiddleAbs n h (fun j=>s*v j)=wholeMiddleAbs n h v:=by
  have h:|s|=1:=by rcases sq_eq_one_iff.mp sg with e|e <;>simp [e]
  simp only [wholeMiddleAbs,abs_mul,h,one_mul]

theorem scalar_whole_word (n h j:ℕ)(a b c:ℕ→ℝ)(s:ℝ):
    wholeDriftWord n h (fun i=>s*a i) (fun i=>s*b i) (fun i=>s*c i) j=
      s*wholeDriftWord n h a b c j:=by
  unfold wholeDriftWord
  split_ifs <;>rfl

theorem whole_signed_drift_relative_from_rows {Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (ν:Measure ℝ)[IsProbabilityMeasure ν](u:Y→ℕ→ℝ)(raw:MeasurePreserving u W (Measure.infinitePi (fun _:ℕ=>ν)))
    (H:MemLp (fun x:ℝ=>x) 2 ν)(n:ℕ)(even:Even n)(n4:4≤n)
    (J:ℕ){C μ s:ℝ}(sg:s^2=1)(cp:0≤C)(mp:0<μ)
    (Jh:J≤prefixCover (2*(n/4)))(hJ:2^J≤2*(n/4))
    {A B:Set Y}(ma:MeasurableSet A)(mb:MeasurableSet B)
    (I:∀i,i<prefixCover (2*(n/4))→Integrable (fun y=>driftRow (u y) i) W)
    (PA:∀i,i<prefixCover (2*(n/4))→((∫y in A,driftRow (u y) i ∂W)/W.real A)^2≤C*(2*(2:ℝ)^i))
    (PB:∀i,i<prefixCover (2*(n/4))→((∫y in B,driftRow (u y) i ∂W)/W.real B)^2≤C*(2*(2:ℝ)^i)):
    let h:=2*(n/4)
    let V:=Measure.pi fun _:Fin 3=>W
    let E:=endsEvent A B
    let w:=fun (z:Fin 3→Y)(i:ℕ)=>wholeDriftWord n h (u (z 0)) (u (z 1)) (u (z 2)) i
    V.real (E∩{z|∃x∈Icc (exp (-1/(Nat.cast (2^J:ℕ):ℝ))) 1,
      (kac (n+1) (fun i=>μ+s*w z i)).eval x≤0 ∨ (kac (n+1) (fun i=>μ+s*w z (n-i))).eval x≤0})/V.real E≤
      (4*(sqrt C*sqrt 2/(sqrt 2-1)+sqrt C*sqrt 2/(1-(sqrt 2)⁻¹))*((sqrt 2)⁻¹)^J+
        3*(∫x,|x| ∂ν)/(h:ℝ))/(μ/8):=by
  let h:=2*(n/4)
  let N:=prefixCover h
  let f:=driftBudgetSplit (fun i y=>driftRow (u y) i) J N
  let m:=fun y=>middleMark n ((h:ℝ)^2) (u y)
  let V:=Measure.pi fun _:Fin 3=>W
  let E:=endsEvent A B
  let Z:=fun z:Fin 3→Y=>2*(f (z 0)+f (z 1))+m (z 2)
  have hp:0<h:=by dsimp only [h];omega
  have hp':0<(h:ℝ):=by exact_mod_cast hp
  have split:2*h≤n+1:=by dsimp only [h];omega
  obtain ⟨int,fA⟩:=drift_budget_conditional_mean W A (fun i y=>driftRow (u y) i) cp J N Jh I PA
  obtain ⟨_,fB⟩:=drift_budget_conditional_mean W B (fun i y=>driftRow (u y) i) cp J N Jh I PB
  have mf:Measurable f:=by
    have mr(i:ℕ):Measurable (fun y=>driftRow (u y) i):=(runAbs_meas _).comp
      (Measurable.of_eval fun j=>(measurable_pi_apply (firstDyadSite i+j)).comp raw.measurable)
    exact ((Finset.measurable_fun_sum _ (fun i _=>mr i)).div_const _).add
          (Finset.measurable_fun_sum _ (fun i _=>(mr i).div_const _))
  obtain ⟨mm,im,mmean⟩:=physical_middle_mean W ν u raw H n ((h:ℝ)^2)
  have m0(y:Y):0≤m y:=div_nonneg (sum_nonneg fun _ _=>abs_nonneg _) (sqrt_nonneg _)
  have f0(y:Y):0≤f y:=add_nonneg (div_nonneg (sum_nonneg fun _ _=>runAbs_nonneg ..) (by positivity))
    (sum_nonneg fun _ _=>div_nonneg (runAbs_nonneg ..) (by positivity))
  let a:=(sqrt C*sqrt 2/(sqrt 2-1)+sqrt C*sqrt 2/(1-(sqrt 2)⁻¹))*((sqrt 2)⁻¹)^J
  let b:=3*(∫x,|x| ∂ν)/(h:ℝ)
  have s0:0<sqrt 2-1:=sub_pos.mpr Real.one_lt_sqrt_two
  have t0:0<1-(sqrt 2)⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)
  have p0:0≤a:=by dsimp only [a];positivity
  have b0:0≤b:=div_nonneg (mul_nonneg (by norm_num) (integral_nonneg (fun _=>abs_nonneg _))) hp'.le
  have mprice:(∫y,m y ∂W)≤b:=by
    rw [mmean,Real.sqrt_sq hp'.le]
    have c:((middleSlots n).card:ℝ)≤3:=by rcases middle_slots_size even with h|h <;>simp [h]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right c (integral_nonneg (fun _=>abs_nonneg _))) hp'.le
  obtain ⟨iz,price⟩:=three_observation_sum W f m int im mf mm 1
  have price':(∫z in E,Z z ∂V)/V.real E≤4*a+b:=by
    have X:=price A B ma mb (by norm_num) a b p0 b0 fA fB mprice
    norm_num at X
    exact X
  have nonneg(z:Fin 3→Y):0≤Z z:=add_nonneg (mul_nonneg (by norm_num) (add_nonneg (f0 _) (f0 _))) (m0 _)
  have me:MeasurableSet E:=by
    change MeasurableSet ((fun z:Fin 3→Y=>z 0) ⁻¹' A∩(fun z:Fin 3→Y=>z 1) ⁻¹' B)
    exact (ma.preimage (measurable_pi_apply 0)).inter (mb.preimage (measurable_pi_apply 1))
  have iZ:Integrable Z V:=by
    norm_num at iz
    exact iz
  have mark:=conditional_markov_real V me nonneg iZ (show 0<μ/8 by positivity)
  let w:=fun (z:Fin 3→Y)(i:ℕ)=>wholeDriftWord n h (u (z 0)) (u (z 1)) (u (z 2)) i
  have incl:E∩{z|∃x∈Icc (exp (-1/(Nat.cast (2^J:ℕ):ℝ))) 1,
      (kac (n+1) (fun i=>μ+s*w z i)).eval x≤0 ∨ (kac (n+1) (fun i=>μ+s*w z (n-i))).eval x≤0}⊆E∩{z|μ/8≤Z z}:=by
    rintro z ⟨ze,x,xmem,bad⟩
    refine ⟨ze,?_⟩
    by_contra! hbad
    change ¬ μ/8≤Z z at hbad
    have zlo:Z z≤μ/8:=(lt_of_not_ge hbad).le
    have own(y:Y)(k:ℕ)(kh:k≤h):abs (pref (u y) k)≤((Nat.cast (2^J:ℕ):ℝ)+k)*f y:=by
      have U:=drift_budget_prefix J N k (u y) (kh.trans (prefixCover_large h))
      rw [drift_split_eq J N Jh] at U
      simpa only [f,driftBudgetSplit,Nat.cast_pow,Nat.cast_ofNat] using U
    have mid:wholeMiddleAbs n h (u (z 2))/(h:ℝ)=m (z 2):=by
      simpa only [h,m,Nat.cast_mul,Nat.cast_ofNat] using (whole_middle_mark_eq n (u (z 2)) hp).symm
    have Zb:2*(f (z 0)+f (z 1))+wholeMiddleAbs n h (u (z 2))/(h:ℝ)≤μ/8:=by rw [mid];exact zlo
    have pos:=whole_drift_both n h (2^J) hp (by positivity) split (by omega)
      (fun i=>s*u (z 0) i) (fun i=>s*u (z 1) i) (fun i=>s*u (z 2) i)
      (f0 _) (f0 _) mp
      (fun i hi=>by rw [scalar_pref_abs _ _ sg];exact own (z 0) i hi)
      (fun i hi=>by rw [scalar_pref_abs _ _ sg];exact own (z 1) i hi)
      (by rw [scalar_whole_middle _ _ _ sg];exact Zb) xmem.1 xmem.2
    simp_rw [scalar_whole_word] at pos
    exact bad.elim (fun h=>not_lt_of_ge h pos.1) (fun h=>not_lt_of_ge h pos.2)
  have U:V.real (E∩{z|∃x∈Icc (exp (-1/(Nat.cast (2^J:ℕ):ℝ))) 1,
      (kac (n+1) (fun i=>μ+s*w z i)).eval x≤0 ∨ (kac (n+1) (fun i=>μ+s*w z (n-i))).eval x≤0})/V.real E≤
      (4*a+b)/(μ/8):=(div_le_div_of_nonneg_right (measureReal_mono incl (measure_ne_top V _)) measureReal_nonneg).trans
        (mark.trans (div_le_div_of_nonneg_right price' (by positivity)))
  simpa only [a,b,mul_assoc] using U

#print axioms whole_signed_drift_relative_from_rows
end KiwiLean.R033
