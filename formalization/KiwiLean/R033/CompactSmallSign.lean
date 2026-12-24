import KiwiLean.R033.ConditionalSeriesContact
/-! Full compact small-end sign decision, including x=0, for an
arbitrary coefficient law having an atom at zero.  The indicator that
the constant term is positive is retained rather than dropped.  All
positive and negative compact pieces can be tested simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology
theorem kacSeries_zero (v:ℕ→ℝ):kacSeries v 0=v 0:=by
  unfold kacSeries
  rw [tsum_eq_single 0 (fun j hj=>by simp [zero_pow hj])]
  simp

theorem compact_small_end_sign {Ω Λ:Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ:Measure Ω} [IsProbabilityMeasure μ] {Q:Measure Λ} [IsProbabilityMeasure Q]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c))
    (X:ℕ→Ω→ℝ) (ind:iIndepFun X μ) (iid:∀i,HasLaw (X i) ν μ)
    (Y:ℕ→Λ→ℝ) (int:∀i,Integrable (Y i) Q) {D C:ℝ} (mom:∀i,(∫w,|Y i w| ∂Q)≤C)
    (c:ℕ) (price:∀n:ℕ,0<n→∀E:Set (Fin n→ℝ),MeasurableSet E→
      (Q.real {w|(fun j:Fin n=>Y j w)∈E})^2≤D*(n:ℝ)^c*μ.real {w|(fun j:Fin n=>X j w)∈E})
    (I:Set ℝ) (hI:IsCompact I) {r:ℝ} (r1:r<1) (rng:∀x∈I,|x|≤r):
    ∀ᵐ w ∂Q,0<Y 0 w→((∀x∈I,0≤kacSeries (fun j=>Y j w) x) ↔
                             (∀x∈I,0<kacSeries (fun j=>Y j w) x)):=by
  let d:=fun j:ℕ=>(1:ℝ)/((j:ℝ)+1)
  let A:=fun j:ℕ=>I∩{x:ℝ|d j≤|x|}
  have cut(j:ℕ):∀ᵐ w ∂Q,¬((∀x∈A j,0≤kacSeries (fun i=>Y i w) x)∧
             ∃x∈A j,kacSeries (fun i=>Y i w) x=0):=by
    by_cases h:d j≤r
    · exact conditional_kac_contact_null ν nc X ind iid Y int mom c price (A j)
        (hI.inter_right (isClosed_le continuous_const continuous_abs)) (by dsimp only [d];positivity) h r1
        (fun x hx=>⟨hx.2,rng x hx.1⟩)
    · apply ae_of_all;intro w e;obtain ⟨x,hx,_⟩:=e.2
      exact h (hx.2.trans (rng x hx.1))
  filter_upwards [ae_all_iff.mpr cut] with w h
  intro positive
  constructor
  · intro nonnegative x hx
    by_cases x0:x=0
    · subst x;simpa only [kacSeries_zero] using positive
    have ax:0< |x|:=abs_pos.mpr x0
    obtain ⟨j,hj⟩:=exists_nat_gt (1/|x|)
    have small:d j≤|x|:=by
      apply (div_le_iff₀ (by positivity:(0:ℝ)<(j:ℝ)+1)).2
      have z:=(div_lt_iff₀ ax).1 hj
      nlinarith only [z,ax]
    refine lt_of_le_of_ne (nonnegative x hx) ?_
    intro z
    exact h j ⟨fun y hy=>nonnegative y hy.1,x,⟨hx,small⟩,z.symm⟩
  · exact fun H x hx=>(H x hx).le

theorem ordinary_compact_small_end {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c))
    (X:ℕ→Ω→ℝ) (ind:iIndepFun X μ) (iid:∀i,HasLaw (X i) ν μ)
    (int:Integrable (fun x:ℝ=>x) ν) (I:Set ℝ) (hI:IsCompact I) {r:ℝ} (r1:r<1)
    (rng:∀x∈I,|x|≤r):
    ∀ᵐ w ∂μ,0<X 0 w→((∀x∈I,0≤kacSeries (fun j=>X j w) x) ↔
                             (∀x∈I,0<kacSeries (fun j=>X j w) x)):=by
  have mom(i:ℕ):(∫w,|X i w| ∂μ)≤∫z,|z| ∂ν:=((iid i).integral_comp (f:=fun z:ℝ=>|z|) continuous_abs.aestronglyMeasurable).le
  apply compact_small_end_sign ν nc X ind iid X (fun i=>(iid i).integrable int) mom (D:=1) 0 _ I hI r1 rng
  intro n _ E _
  simp only [pow_zero,mul_one,one_mul]
  let B:=(μ.real {w|(fun j:Fin n=>X j w)∈E})
  have h0:0≤B:=measureReal_nonneg
  have h1:B≤1:=measureReal_le_one
  change B^2≤B
  nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
#print axioms compact_small_end_sign
#print axioms ordinary_compact_small_end
end KiwiLean.R033
