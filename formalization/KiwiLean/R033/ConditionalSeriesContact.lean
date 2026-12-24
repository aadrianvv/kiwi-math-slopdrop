import KiwiLean.R033.LacunarySuperpoly
import KiwiLean.R033.SeriesTail
/-! Genuine contact exclusion for the limiting Kac series. Conditioning
may destroy independence and absolute continuity on the entire sequence.
An arbitrarily large fixed polynomial loss on each finite prefix is
permitted, even after Cauchy--Schwarz. This does not assume the sharper
prefix exponent from the manuscript. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem ae_not_eventually_small {Ω:Type*} [MeasurableSpace Ω] {Q:Measure Ω} [IsProbabilityMeasure Q]
    (E:ℕ→Set Ω) (h:Tendsto (fun n=>Q.real (E n)) atTop (𝓝 0)):
    ∀ᵐ w ∂Q,¬(∀ᶠ n in atTop,w∈E n):=by
  let B:=fun k:ℕ=>{w|∀n≥k,w∈E n}
  have z(k:ℕ):Q (B k)=0:=by
    apply (measureReal_eq_zero_iff (measure_ne_top Q _)).1
    apply le_antisymm _ measureReal_nonneg
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [eventually_ge_atTop k] with n hk
    exact measureReal_mono (fun w hw=>hw n hk)
  have all:Q (⋃k,B k)=0:=measure_iUnion_null z
  apply ae_iff.mpr
  apply measure_mono_null _ all
  intro w hw
  change ¬¬(∀ᶠ n in atTop,w∈E n) at hw
  exact mem_iUnion.mpr (eventually_atTop.1 (not_not.mp hw))

theorem conditional_kac_contact_null {Ω Λ:Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ:Measure Ω} [IsProbabilityMeasure μ] {Q:Measure Λ} [IsProbabilityMeasure Q]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c))
    (X:ℕ→Ω→ℝ) (ind:iIndepFun X μ) (iid:∀i,HasLaw (X i) ν μ)
    (Y:ℕ→Λ→ℝ) (int:∀i,Integrable (Y i) Q) {D C:ℝ} (mom:∀i,(∫w,|Y i w| ∂Q)≤C)
    (c:ℕ) (price:∀n:ℕ,0<n→∀E:Set (Fin n→ℝ),MeasurableSet E→
      (Q.real {w|(fun j:Fin n=>Y j w)∈E})^2≤D*(n:ℝ)^c*μ.real {w|(fun j:Fin n=>X j w)∈E})
    (I:Set ℝ) (hI:IsCompact I) {d r:ℝ} (d0:0<d) (dr:d≤r) (r1:r<1)
    (rng:∀x∈I,d≤|x| ∧ |x|≤r):
    ∀ᵐ w ∂Q,¬((∀x∈I,0≤kacSeries (fun j=>Y j w) x)∧∃x∈I,kacSeries (fun j=>Y j w) x=0):=by
  obtain ⟨s,rs,s1⟩:=exists_between r1
  have r0:=d0.le.trans dr
  have s0:=r0.trans_lt rs
  let E:=fun n=>kacNear n I (s^n)
  let A:=fun n=>{w|(fun j:Fin n=>X j w)∈E n}
  let B:=fun n=>{w|(fun j:Fin n=>Y j w)∈E n}
  have eq {Ψ:Type} (Z:ℕ→Ψ→ℝ) (w:Ψ) (n:ℕ)(x:ℝ):
      finiteKac n (fun j:Fin n=>Z j w) x=(kac n (fun i=>Z i w)).eval x:=by
    unfold finiteKac;rw [kac_eval,Fin.sum_univ_eq_sum_range (fun j=>Z j w*x^j) n]
  have ord:Tendsto (fun n:ℕ=>(n:ℝ)^c*μ.real (A n)) atTop (𝓝 0):=by
    change Tendsto (fun n:ℕ=>(n:ℝ)^c*μ.real {w|(∀x∈I,-s^n≤finiteKac n (fun j=>X j w) x)∧
      ∃x∈I,finiteKac n (fun j=>X j w) x≤s^n}) atTop (𝓝 0)
    simp_rw [eq X]
    exact kac_contact_superpolynomial ν nc X ind iid I hI d0 dr r1 rng s0.le s1 c
  have sq:Tendsto (fun n:ℕ=>(Q.real (B n))^2) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall (fun n=>sq_nonneg _)) _
      (by simpa only [mul_zero] using (tendsto_const_nhds (x:=D)).mul ord)
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [← mul_assoc] using price n hn (E n) (kacNear_closed n I hI _).measurableSet
  have small:Tendsto (fun n=>Q.real (B n)) atTop (𝓝 0):=by
    simpa only [Real.sqrt_sq (measureReal_nonneg (μ:=Q) (s:=_)),Real.sqrt_zero,Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp sq)
  filter_upwards [ae_not_eventually_small B small,ae_compact_kac_tail Y int mom r0 rs s1] with w no approx
  rintro ⟨positive,⟨x,hx,zero⟩⟩
  apply no
  filter_upwards [approx] with n close
  constructor
  · intro y hy
    rw [eq Y]
    have Z:=abs_le.mp (close y (rng y hy).2)
    linarith only [Z.2,positive y hy]
  · refine ⟨x,hx,?_⟩
    rw [eq Y]
    have Z:=abs_le.mp (close x (rng x hx).2)
    rw [zero] at Z
    linarith only [Z.1]
#print axioms conditional_kac_contact_null
end KiwiLean.R033
