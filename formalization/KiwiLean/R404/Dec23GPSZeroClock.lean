import KiwiLean.R404.Dec23GPSConditionalFirstClock

/-! No excluded observation times: both one-sided paths agree with the
original critical configuration at zero, outside the two zero-clock atoms.
This also covers the degenerate entire window T=0. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Classical
namespace KiwiLean.R404.GPSPoisson
open Triangular Triangular.GPSMarks
variable {J Z:Type*} [Fintype J] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Nonempty Z]

theorem conditional_signed_clock_all (S:Finset Site) {z:S→Z} (inject:Injective z)
    (r T:ℝ) (hr:0≤r) (hT:0≤T) (w:Config) (τ:J→Bias) :
    clockPairLaw.map (fixedSigned S r T hr w τ)=
      let a:ℝ≥0:=⟨r*T,mul_nonneg hr hT⟩
      let P:=actualCloud (timed (spatial a z))
      (P.prod P).map (empiricalSigned (S.restrict w) z τ) := by
  let a:ℝ≥0:=⟨r*T,mul_nonneg hr hT⟩
  let P:=actualCloud (timed (spatial a z))
  let V:=Measure.pi fun _:S=>(volume:Measure Bias)
  let A:=allAt (arrived z) τ
  let F:=allAt (turned (I:=S) a) τ
  let R:=render (S.restrict w) (J:=J)
  have cut:MeasurePreserving S.restrict markLaw V :=
    ⟨Measurable.of_eval (fun i=>measurable_pi_apply i.val),Measure.infinitePi_map_restrict (fun _:Site=>(volume:Measure Bias))⟩
  have two:=cut.prod cut
  have AF:Measurable A:=Measurable.of_eval (fun ij=>(measurable_pi_apply ij.1).comp
    (occupancy_meas (siteCell z (fun _=>τ ij.2)) (siteCell_meas z _)))
  have FF:Measurable F:=Measurable.of_eval (fun ij=>(measurable_threshold _).comp (measurable_pi_apply ij.1))
  have AA:Measurable (Prod.map A A):=AF.prodMap AF
  have PP:Measurable (Prod.map F F):=FF.prodMap FF
  have RR:Measurable R:=measurable_of_countable _
  have law:P.map A=V.map F:=first_arrival_law a inject τ
  have pair:(P.prod P).map (Prod.map A A)=(V.prod V).map (Prod.map F F):=by
    rw [←Measure.map_prod_map P P AF AF,←Measure.map_prod_map V V FF FF,law]
  let b:=fun j=>activatedBias (a:ℝ) (τ j) a.property (τ j).property.1
  have same (j:J):activatedBias r (T*(τ j:ℝ)) hr (mul_nonneg hT (τ j).property.1)=b j:=by
    apply Subtype.ext
    change 1-Real.exp (-(r*(T*(τ j:ℝ))))=1-Real.exp (-((r*T)*(τ j:ℝ)))
    rw [mul_assoc]
  have no:∀ᵐ u ∂clockPairLaw,∀ij:S×J,u.2 ij.1.val≠b ij.2:=by
    apply ae_all_iff.mpr;intro ij
    have H:MeasurePreserving (fun u:ClockPair=>u.2 ij.1.val) clockPairLaw (volume:Measure Bias):=
      (measurePreserving_eval_infinitePi (fun _:Site=>(volume:Measure Bias)) ij.1.val).comp measurePreserving_snd
    exact H.quasiMeasurePreserving.tendsto_ae.eventually (volume.ae_ne (b ij.2))
  have noFirst:∀ᵐ u ∂clockPairLaw,∀ij:S×J,u.1 ij.1.val≠b ij.2:=by
    apply ae_all_iff.mpr;intro ij
    have H:MeasurePreserving (fun u:ClockPair=>u.1 ij.1.val) clockPairLaw (volume:Measure Bias):=
      (measurePreserving_eval_infinitePi (fun _:Site=>(volume:Measure Bias)) ij.1.val).comp measurePreserving_fst
    exact H.quasiMeasurePreserving.tendsto_ae.eventually (volume.ae_ne (b ij.2))
  have agree:fixedSigned S r T hr w τ =ᵐ[clockPairLaw] (R ∘ Prod.map F F ∘ Prod.map S.restrict S.restrict):=by
    filter_upwards [no,noFirst] with u hu hf;funext ij
    have nonneg:0≤T*(τ ij.2:ℝ):=mul_nonneg hT (τ ij.2).property.1
    by_cases zero:T*(τ ij.2:ℝ)=0
    · have eq:activatedBias r 0 hr le_rfl=b ij.2:=by simpa only [zero] using same ij.2
      have bz:(b ij.2:ℝ)=0:=by change 1-Real.exp (-((r*T)*(τ ij.2:ℝ)))=0;rw [mul_assoc,zero];simp
      have first:¬u.1 ij.1.val≤b ij.2:=by
        intro h;apply hf ij;apply le_antisymm h
        change (b ij.2:ℝ)≤(u.1 ij.1.val:ℝ);rw [bz];exact (u.1 ij.1.val).property.1
      have second:¬u.2 ij.1.val≤b ij.2:=by
        intro h;apply hu ij;apply le_antisymm h
        change (b ij.2:ℝ)≤(u.2 ij.1.val:ℝ);rw [bz];exact (u.2 ij.1.val).property.1
      change (twoStep r hr (w,u) (T*(τ ij.2:ℝ)) ij.1.val,twoStep r hr (w,u) (-(T*(τ ij.2:ℝ))) ij.1.val)=
        (w ij.1.val || threshold (b ij.2) (u.1 ij.1.val),w ij.1.val && !threshold (b ij.2) (u.2 ij.1.val))
      simp only [zero,neg_zero,twoStep,lt_irrefl,dite_false,eq,threshold,decide_eq_false first,decide_eq_false second,
        Bool.or_false,Bool.not_false,Bool.and_true]
    have pos:0<T*(τ ij.2:ℝ):=lt_of_le_of_ne nonneg (Ne.symm zero)
    have neg:-(T*(τ ij.2:ℝ))<0:=neg_lt_zero.mpr pos
    have bool:decide (b ij.2≤u.2 ij.1.val)= !(decide (u.2 ij.1.val≤b ij.2)):=by
      by_cases h:u.2 ij.1.val≤b ij.2
      · simp [h,show ¬b ij.2≤u.2 ij.1.val from fun back=>hu ij (le_antisymm h back)]
      · simp [h,(lt_of_not_ge h).le]
    change (twoStep r hr (w,u) (T*(τ ij.2:ℝ)) ij.1.val,twoStep r hr (w,u) (-(T*(τ ij.2:ℝ))) ij.1.val)=
      (w ij.1.val || threshold (b ij.2) (u.1 ij.1.val),w ij.1.val && !threshold (b ij.2) (u.2 ij.1.val))
    simp only [twoStep,dite_eq_right pos.not_gt,dite_eq_left neg,neg_neg,same,threshold,bool]

  change clockPairLaw.map (fixedSigned S r T hr w τ)=(P.prod P).map (R ∘ Prod.map A A)
  rw [Measure.map_congr agree]
  change (markLaw.prod markLaw).map ((R ∘ Prod.map F F) ∘ Prod.map S.restrict S.restrict) = _
  rw [←Measure.map_map (RR.comp PP) two.measurable,two.map_eq,←Measure.map_map RR PP,
    ←pair,Measure.map_map RR AA]

#print axioms conditional_signed_clock_all
end KiwiLean.R404.GPSPoisson
