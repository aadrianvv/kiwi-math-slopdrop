import ConditionalChains
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! No change-of-variables determinant is asserted: enumerating a subset
and its complement and reflecting the lower coordinates really preserve
the relevant product Lebesgue measures, including dimension zero. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function
open scoped ENNReal BigOperators
variable {m : ℕ}

private lemma selected_meas (x : ℕ→ℝ) (hx : StrictMono x) (U : Fin m→ℝ) (s : Finset (Fin m)) :
    MeasurableSet (selectedChain x U s) := by
  unfold selectedChain
  rw [polygonalPoly_eq (hx.comp (selectedIndex_strictMono s))]
  have H (A : Fin s.card→Fin s.card→ℝ) (W : Fin s.card→ℝ) :
      MeasurableSet (ChainPoly A W) := by
    have E : ChainPoly A W = ⋂ i, {z : Fin s.card→ℝ | 0≤z i} ∩ {z | z i≤W i} ∩
        {z | neighbor A z i≤z i} := by
      ext z; simp only [ChainPoly,mem_ofPred_eq,mem_iInter,mem_inter_iff,and_assoc]
    rw [E]; exact MeasurableSet.iInter fun i => ((measurableSet_le measurable_const
      (measurable_pi_apply i)).inter (measurableSet_le (measurable_pi_apply i) measurable_const)).inter
      (measurableSet_le (continuous_neighbor A i).measurable (measurable_pi_apply i))
  exact H _ _

lemma reindex_preserving {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι≃ι') :
    MeasurePreserving (fun z : ι'→ℝ => z ∘ e) volume volume := by
  have eq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι=>ℝ) e.symm) = fun z=>z ∘ e := by
    funext z i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ : ι=>ℝ) z (e i))
  rw [←eq]; exact volume_measurePreserving_piCongrLeft _ _

private lemma split_signed_preserving (s : Finset (Fin m)) :
    MeasurePreserving (fun y : Fin m→ℝ => (pick s y,pick sᶜ (-y)))
      volume ((volume : Measure (Fin s.card→ℝ)).prod (volume : Measure (Fin sᶜ.card→ℝ))) := by
  classical
  let L : Fin s.card≃↥s := (s.orderIsoOfFin rfl).toEquiv
  let R : Fin sᶜ.card≃{i : Fin m // i∉s} :=
    (sᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight (fun i=>Finset.mem_compl))
  let e : (Fin s.card⊕Fin sᶜ.card)≃Fin m := (Equiv.sumCongr L R).trans (Equiv.sumCompl (fun i=>i∈s))
  have P := reindex_preserving e
  have A := measurePreserving_sumPiEquivProdPi (fun _ : Fin s.card⊕Fin sᶜ.card=>(volume : Measure ℝ))
  have N := Measure.measurePreserving_neg (volume : Measure (Fin sᶜ.card→ℝ))
  have H := ((MeasurePreserving.id (volume : Measure (Fin s.card→ℝ))).prod N).comp (A.comp P)
  exact H

theorem volume_cell (x : ℕ→ℝ) (hx : StrictMono x) (U V : Fin m→ℝ) (s : Finset (Fin m)) :
    volume (cell x U V s) = volume (selectedChain x U s)*volume (selectedChain x V sᶜ) := by
  let f (y : Fin m→ℝ) := (pick s y,pick sᶜ (-y))
  change volume (f ⁻¹' (selectedChain x U s ×ˢ selectedChain x V sᶜ))=_
  rw [(split_signed_preserving s).measure_preimage ((selected_meas x hx U s).prod
    (selected_meas x hx V sᶜ)).nullMeasurableSet,Measure.prod_prod]

private lemma cells_ae_disjoint (x : ℕ→ℝ) (U V : Fin m→ℝ) :
    Pairwise (AEDisjoint (volume : Measure (Fin m→ℝ)) on cell x U V) := by
  classical
  intro s t hst
  have hNZ : ∀ᵐ y : Fin m→ℝ ∂volume, ∀ i, y i≠0 :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin m=>volume) i 0
  have HA : ∀ᵐ y : Fin m→ℝ ∂volume, y∉cell x U V s ∩ cell x U V t := by
    filter_upwards [hNZ] with y hy
    intro hyc
    apply hst
    ext i; constructor
    · intro hi; by_contra hk
      exact hy i (le_antisymm ((cell_sign hyc.2 i).2 hk).1 ((cell_sign hyc.1 i).1 hi).1)
    · intro hi; by_contra hk
      exact hy i (le_antisymm ((cell_sign hyc.1 i).2 hk).1 ((cell_sign hyc.2 i).1 hi).1)
  simpa only [AEDisjoint,not_not,Set.ofPred_mem_eq] using ae_iff.mp HA

/-- Equation (1) with Lebesgue measure on the actual m conditional
heights and the actual convex hull of all m+2 planar sample points. -/
theorem flattened_volume (x : ℕ→ℝ) (hx : StrictMono x) (U V : Fin m→ℝ)
    (hu : ∀i,0≤U i) (hv : ∀i,0≤V i) :
    volume (flattenedEvent x U V) =
      ∑ s : Finset (Fin m), volume (selectedChain x U s)*volume (selectedChain x V sᶜ) := by
  classical
  have ae : flattenedEvent x U V =ᵐ[volume] ⋃ s : Finset (Fin m), cell x U V s := by
    filter_upwards [ae_noThree_fixed_ends (absc m x) (absc_strict hx)] with y hy
    apply propext
    simpa [Set.mem_iUnion] using flattenedEvent_iff_cell x hx U V y hu hv hy
  have hm (s : Finset (Fin m)) : MeasurableSet (cell x U V s) :=
    (split_signed_preserving s).measurable ((selected_meas x hx U s).prod (selected_meas x hx V sᶜ))
  rw [measure_congr ae,measure_iUnion₀ (cells_ae_disjoint x U V) (fun s => (hm s).nullMeasurableSet),
    tsum_fintype]
  simp_rw [volume_cell x hx U V]

theorem flattened_volume_real (x : ℕ→ℝ) (hx : StrictMono x) (U V : Fin m→ℝ)
    (hu : ∀i,0≤U i) (hv : ∀i,0≤V i) :
    volume.real (flattenedEvent x U V) =
      ∑ s : Finset (Fin m), volume.real (selectedChain x U s)*volume.real (selectedChain x V sᶜ) := by
  rw [measureReal_def,flattened_volume x hx U V hu hv,ENNReal.toReal_sum]
  · simp only [measureReal_def,ENNReal.toReal_mul]
  · intro s _; exact ENNReal.mul_ne_top (polygonalPoly_volume_ne_top _ _) (polygonalPoly_volume_ne_top _ _)

/-- The normalized conditional factorial-free probability version: every
interior ordinate is genuinely independent uniform on its chord. -/
theorem conditional_probability (x : ℕ→ℝ) (hx : StrictMono x) (U V : Fin m→ℝ)
    (hu : ∀i,0≤U i) (hv : ∀i,0≤V i) (hwidth : ∀ i,0<U i+V i) :
    (Measure.pi (fun i : Fin m => ProbabilityTheory.cond volume (Icc (-V i) (U i))))
      {y | ConvexIndependent ℝ (fun i : Fin (m+2) => (absc m x i,pad y i))} =
    (∏ i, (ENNReal.ofReal (U i+V i))⁻¹)*
      ∑ s : Finset (Fin m), volume (selectedChain x U s)*volume (selectedChain x V sᶜ) := by
  let I := fun i : Fin m => Icc (-V i) (U i)
  have w (i) : volume (I i)=ENNReal.ofReal (U i+V i) := by simp [I,Real.volume_Icc]
  let inst (i : Fin m) : IsProbabilityMeasure (ProbabilityTheory.cond volume (I i)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [w]; exact ENNReal.ofReal_ne_zero_iff.mpr (hwidth i))
      (by rw [w]; exact ENNReal.ofReal_ne_top)
  let B := univ.pi I
  have hmB : MeasurableSet B := MeasurableSet.univ_pi (fun i=>measurableSet_Icc)
  have eqμ : Measure.pi (fun i : Fin m=>ProbabilityTheory.cond volume (I i)) =
      (∏ i,(ENNReal.ofReal (U i+V i))⁻¹) • (volume : Measure (Fin m→ℝ)).restrict B := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.smul_apply,Measure.restrict_apply (MeasurableSet.univ_pi hs)]
    change _*(Measure.pi (fun _ : Fin m=>volume)) (univ.pi s ∩ univ.pi I)=_
    rw [← Set.pi_inter_distrib,Measure.pi_pi]
    have C (i : Fin m) : (ProbabilityTheory.cond volume (I i)) (s i) =
        (ENNReal.ofReal (U i+V i))⁻¹*volume (I i∩s i) := by
      rw [ProbabilityTheory.cond_apply (show MeasurableSet (I i) from measurableSet_Icc),w]
    simp only [C,Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro i _; rw [inter_comm]
  change (Measure.pi (fun i => ProbabilityTheory.cond volume (I i))) _=_
  rw [eqμ,Measure.smul_apply,Measure.restrict_apply' hmB,smul_eq_mul,←flattened_volume x hx U V hu hv]
  congr 1
  apply congrArg volume
  ext y
  change (ConvexIndependent ℝ (fun i=>(absc m x i,pad y i)) ∧ y∈univ.pi I) ↔ _
  simp only [Set.mem_pi,mem_univ,true_implies,I,mem_Icc,flattenedEvent,mem_ofPred_eq,heightBox,and_comm]

#print axioms flattened_volume
#print axioms conditional_probability
end KiwiLean.S0004.IID
