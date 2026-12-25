import KiwiLean.R033.DyadRowPrices
/-! All three row bills for a two-ended original prefix replacement:
the old prefix at scale H, the cropped own interior, and the distant
reflected interior. A single physical row sequence pays all of them. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def resampleRowBill (J N:ℕ)(v:ℕ→ℝ):ℝ:=
  (∑i∈range J,v i)/(2:ℝ)^J + (∑i∈Ico J N,v i/(2:ℝ)^i) + (∑i∈range N,v i)/(2:ℝ)^N

theorem rowBill_meas {Y:Type*}[MeasurableSpace Y](g:ℕ→Y→ℝ)(m:∀i,Measurable (g i))(J N:ℕ):
    Measurable (fun z=>resampleRowBill J N (fun i=>g i z)):=
  (((Finset.measurable_fun_sum _ (fun i _=>m i)).div_const _).add
   (Finset.measurable_fun_sum _ fun i _=>(m i).div_const _)).add
    ((Finset.measurable_fun_sum _ (fun i _=>m i)).div_const _)

theorem rowBill_nonneg (J N:ℕ){v:ℕ→ℝ}(p:∀i,0≤v i):0≤resampleRowBill J N v:=by
  unfold resampleRowBill
  exact add_nonneg (add_nonneg (div_nonneg (sum_nonneg (fun i _=>p i)) (by positivity))
      (sum_nonneg (fun i _=>div_nonneg (p i) (by positivity)))) (div_nonneg (sum_nonneg (fun i _=>p i)) (by positivity))

theorem rowBill_decay {C:ℝ}(cp:0≤C):∃B:ℝ,0≤B ∧
    ∀{Y:Type*}[MeasurableSpace Y](W:Measure Y)(A:Set Y)(g:ℕ→Y→ℝ)(J N:ℕ),J≤N→
    (∀i,i<N→Integrable (g i) W)→
    (∀i,i<N→((∫y in A,g i y ∂W)/W.real A)^2≤C*(2*(2:ℝ)^i))→
    let V:=fun z=>resampleRowBill J N (fun i=>g i z)
    Integrable V W ∧ (∫z in A,V z ∂W)/W.real A≤B*((sqrt 2)⁻¹)^J:=by
  let L:=sqrt C*sqrt 2/(sqrt 2-1)
  let U:=sqrt C*sqrt 2/(1-(sqrt 2)⁻¹)
  have so:=Real.one_lt_sqrt_two
  have inv:0≤(sqrt 2)⁻¹:=inv_nonneg.mpr (sqrt_nonneg 2)
  have ismall:(sqrt 2)⁻¹≤1:=(inv_lt_one_of_one_lt₀ so).le
  have l:0≤L:=div_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sub_nonneg.mpr so.le)
  have u:0≤U:=div_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sub_nonneg.mpr ismall)
  refine ⟨L+U+L,add_nonneg (add_nonneg l u) l,?_⟩
  intro Y mY W A g J N jn ig bound
  let P:=fun (k:ℕ)(z:Y)=>(∑i∈range k,g i z)/(2:ℝ)^k
  let T:=fun z:Y=>∑i∈Ico J N,g i z/(2:ℝ)^i
  have ip(k:ℕ)(kn:k≤N):Integrable (P k) W:=(integrable_finsetSum _ (fun i hi=>ig i ((mem_range.mp hi).trans_le kn))).div_const _
  have it:Integrable T W:=integrable_finsetSum _ (fun i hi=>(ig i (mem_Ico.mp hi).2).div_const _)
  have cost(k:ℕ)(kn:k≤N):(∫z in A,P k z ∂W)/W.real A≤L*((sqrt 2)⁻¹)^k:=by
    have H:=before_row_price W A g cp k (fun i hi=>ig i (hi.trans_le kn)) (fun i hi=>bound i (hi.trans_le kn))
    change (∫z in A,(∑i∈range k,g i z)/(2:ℝ)^k ∂W)/W.real A≤_
    rw [integral_div]
    calc _ = ((∫z in A,∑i∈range k,g i z ∂W)/W.real A)/(2:ℝ)^k:=by ring
         _ ≤ (L*sqrt 2^k)/(2:ℝ)^k:=div_le_div_of_nonneg_right H (by positivity)
         _ = _:=by
           rw [←sqrt_two_pow_sq k,inv_pow]
           have z:(sqrt 2^k:ℝ)≠0:=by positivity
           field_simp [z]
  have t: (∫z in A,T z ∂W)/W.real A≤U*((sqrt 2)⁻¹)^J:=
      after_row_price W A g cp J N (fun i hi=>ig i (mem_Ico.mp hi).2) (fun i hi=>bound i (mem_Ico.mp hi).2)
  have n:(∫z in A,P N z ∂W)/W.real A≤L*((sqrt 2)⁻¹)^J:=(cost N le_rfl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one inv ismall jn) l)
  refine ⟨((ip J jn).add it).add (ip N le_rfl),?_⟩
  change (∫z in A,(P J z+T z)+P N z ∂W)/W.real A≤_
  rw [integral_add (f:=fun z=>P J z+T z) (g:=P N) ((ip J jn).add it).integrableOn (ip N le_rfl).integrableOn,integral_add (f:=P J) (g:=T) (ip J jn).integrableOn it.integrableOn,
      add_div,add_div,add_mul,add_mul]
  exact add_le_add (add_le_add (cost J jn) t) n
#print axioms rowBill_decay
end KiwiLean.R033
