import KiwiLean.R404.TriangularWiredCircuitConditionalLaws

/-! R404: sample one common exterior and independent interiors in
two actual conditional site laws with the same wired continuation.
This makes the fixed-label coupling explicit and supports it on
pairs agreeing outside the strict inner component, including the
open circuit sites. No estimate for matching labels is assumed. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

private def joinTwoColors (S : Set Site) (u : (S → Bool) × (↥(Sᶜ) → Bool)) : Config :=
  fun x => if h : x ∈ S then u.1 ⟨x,h⟩ else u.2 ⟨x,h⟩

private theorem joinTwoColors_measurable (S : Set Site) : Measurable (joinTwoColors S) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ S
  · simp only [joinTwoColors,dite_eq_left hx]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [joinTwoColors,dite_eq_right hx]
    exact (measurable_pi_apply _).comp measurable_snd

private theorem joinTwoColors_read (S : Set Site) :
    (joinTwoColors S) ∘ (fun ω : Config => (readColors S ω, readColors Sᶜ ω)) = id := by
  funext ω x
  by_cases hx : x ∈ S <;> simp [joinTwoColors,readColors,hx]

private theorem readTwoColors_preserving (S : Set Site) (p : Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (fun ω : Config => (readColors S ω, readColors Sᶜ ω)) (siteLaw p)
      ((colorsOnLaw S p).prod (colorsOnLaw Sᶜ p)) := by
  have h₁ := measurePreserving_readColors S p
  have h₂ := measurePreserving_readColors Sᶜ p
  have hInd := iIndepFun.indepFun_set S Sᶜ disjoint_compl_right (independent_site_bits p)
    (fun z => measurable_pi_apply z)
  refine ⟨h₁.measurable.prodMk h₂.measurable,?_⟩
  have H := hInd.map_prod_eq_prod_map_map h₁.measurable.aemeasurable h₂.measurable.aemeasurable
  rwa [h₁.map_eq,h₂.map_eq] at H

private theorem cond_product_both {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : Set X) (F : Set Y) :
    (μ.prod ν)[|E ×ˢ F] = (μ[|E]).prod (ν[|F]) := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.prod_restrict,
    Measure.prod_prod,ENNReal.mul_inv (Or.inr (measure_ne_top ν F)) (Or.inl (measure_ne_top μ E))]

private theorem joinTwoColors_conditioned (S : Set Site) (p : Set.Icc (0 : ℝ) 1)
    {B : Set (S → Bool)} {C : Set (↥(Sᶜ) → Bool)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    MeasurePreserving (joinTwoColors S)
      (((colorsOnLaw S p)[|B]).prod ((colorsOnLaw Sᶜ p)[|C]))
      ((siteLaw p)[|readColors S ⁻¹' B ∩ readColors Sᶜ ⁻¹' C]) := by
  have h := measurePreserving_cond_preimage (readTwoColors_preserving S p) (hB.prod hC)
  rw [cond_product_both] at h
  refine ⟨joinTwoColors_measurable S,?_⟩
  rw [← h.map_eq,Measure.map_map (joinTwoColors_measurable S) h.measurable,joinTwoColors_read,Measure.map_id]
  rfl

private theorem nonzero_cond_factors (S : Set Site) (p : Set.Icc (0 : ℝ) 1)
    {B : Set (S → Bool)} {C : Set (↥(Sᶜ) → Bool)} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hP : siteLaw p (readColors S ⁻¹' B ∩ readColors Sᶜ ⁻¹' C) ≠ 0) :
    colorsOnLaw S p B ≠ 0 ∧ colorsOnLaw Sᶜ p C ≠ 0 := by
  have h := readTwoColors_preserving S p
  have hEq : siteLaw p (readColors S ⁻¹' B ∩ readColors Sᶜ ⁻¹' C) =
      colorsOnLaw S p B * colorsOnLaw Sᶜ p C := by
    change siteLaw p ((fun ω : Config => (readColors S ω,readColors Sᶜ ω)) ⁻¹' (B ×ˢ C)) = _
    rw [← Measure.map_apply h.measurable (hB.prod hC),h.map_eq,Measure.prod_prod]
  rw [hEq] at hP
  exact mul_ne_zero_iff.mp hP

private theorem measurableSet_eqOn_read (S : Set Site) :
    MeasurableSet {q : Config × Config | Set.EqOn q.1 q.2 S} := by
  have h : {q : Config × Config | Set.EqOn q.1 q.2 S} =
      ⋂ z : S, {q | q.1 z.val = q.2 z.val} := by
    ext q
    simp [Set.EqOn]
  rw [h]
  exact MeasurableSet.iInter fun z => measurableSet_eq_fun ((measurable_pi_apply z.val).comp measurable_fst)
      ((measurable_pi_apply z.val).comp measurable_snd)

theorem conditional_two_block_coupling (S : Set Site) (p : Set.Icc (0 : ℝ) 1)
    {B₁ B₂ : Set (S → Bool)} {T : Set (↥(Sᶜ) → Bool)} (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) (hT : MeasurableSet T)
    (hP₁ : siteLaw p (readColors S ⁻¹' B₁ ∩ readColors Sᶜ ⁻¹' T) ≠ 0)
    (hP₂ : siteLaw p (readColors S ⁻¹' B₂ ∩ readColors Sᶜ ⁻¹' T) ≠ 0) :
    ∃ γ : Measure (Config × Config), IsProbabilityMeasure γ ∧
      MeasurePreserving Prod.fst γ ((siteLaw p)[|readColors S ⁻¹' B₁ ∩ readColors Sᶜ ⁻¹' T]) ∧
      MeasurePreserving Prod.snd γ ((siteLaw p)[|readColors S ⁻¹' B₂ ∩ readColors Sᶜ ⁻¹' T]) ∧
      ∀ᵐ q ∂γ, Set.EqOn q.1 q.2 Sᶜ := by
  let μ₁ := (colorsOnLaw S p)[|B₁]
  let μ₂ := (colorsOnLaw S p)[|B₂]
  let ν := (colorsOnLaw Sᶜ p)[|T]
  obtain ⟨hb₁,ht⟩ := nonzero_cond_factors S p hB₁ hT hP₁
  have hb₂ := (nonzero_cond_factors S p hB₂ hT hP₂).1
  let : IsProbabilityMeasure μ₁ := cond_isProbabilityMeasure hb₁
  let : IsProbabilityMeasure μ₂ := cond_isProbabilityMeasure hb₂
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure ht
  let Z := ((S → Bool) × (S → Bool)) × (↥(Sᶜ) → Bool)
  let M := (μ₁.prod μ₂).prod ν
  let a₁ (u : Z) := (u.1.1,u.2)
  let a₂ (u : Z) := (u.1.2,u.2)
  let W (u : Z) : Config × Config := (joinTwoColors S (a₁ u),joinTwoColors S (a₂ u))
  have h₁ : MeasurePreserving a₁ M (μ₁.prod ν) :=
    (measurePreserving_fst : MeasurePreserving Prod.fst (μ₁.prod μ₂) μ₁).prod (MeasurePreserving.id ν)
  have h₂ : MeasurePreserving a₂ M (μ₂.prod ν) :=
    (measurePreserving_snd : MeasurePreserving Prod.snd (μ₁.prod μ₂) μ₂).prod (MeasurePreserving.id ν)
  have hw : Measurable W :=
    ((joinTwoColors_measurable S).comp h₁.measurable).prodMk ((joinTwoColors_measurable S).comp h₂.measurable)
  let γ := M.map W
  let : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr inferInstance
  refine ⟨γ,inferInstance,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · rw [show γ = Measure.map W M from rfl,Measure.map_map measurable_fst hw]
    exact ((joinTwoColors_conditioned S p hB₁ hT).comp h₁).map_eq
  · rw [show γ = Measure.map W M from rfl,Measure.map_map measurable_snd hw]
    exact ((joinTwoColors_conditioned S p hB₂ hT).comp h₂).map_eq
  · change ∀ᵐ q ∂M.map W, Set.EqOn q.1 q.2 Sᶜ
    apply (ae_map_iff hw.aemeasurable (measurableSet_eqOn_read Sᶜ)).mpr
    exact Eventually.of_forall (fun u x hx => by
      have h' : x ∉ S := hx
      simp only [W,joinTwoColors,dite_eq_right h',a₁,a₂])

namespace LatticeCycle

variable (C : LatticeCycle)

/-- Conditional on the same actual circuit being open and connecting
inward, point- and disk-source laws can be coupled to agree
on all exterior and all contour bits, for arbitrary positive
inner records. -/
theorem conditional_common_circuit_coupling (p : Set.Icc (0 : ℝ) 1)
    {c : Site} {A B F : Set Site} (hA : A ⊆ C.inside c) (hB : B ⊆ C.inside c)
    (hF : F ⊆ C.strictExterior c) (hFin : (C.filled c).Finite)
    (I J : Set (C.filled c → Bool))
    (hI : siteLaw p (C.wiredArmCondition c A F I) ≠ 0)
    (hJ : siteLaw p (C.wiredArmCondition c B F J) ≠ 0) :
    ∃ γ : Measure (Config × Config), IsProbabilityMeasure γ ∧
      MeasurePreserving Prod.fst γ ((siteLaw p)[|C.wiredArmCondition c A F I]) ∧
      MeasurePreserving Prod.snd γ ((siteLaw p)[|C.wiredArmCondition c B F J]) ∧
      ∀ᵐ q ∂γ, Set.EqOn q.1 q.2 (C.inside c)ᶜ ∧
        C.vertices ⊆ openSites q.1 ∧ C.vertices ⊆ openSites q.2 := by
  let _ : Finite (C.filled c) := hFin.to_subtype
  let μ := siteLaw p
  let E := C.wiredArmCondition c A F I
  let G := C.wiredArmCondition c B F J
  have hEqE := C.wiredArmCondition_eq_cylinder_inter hA hF I
  have hEqG := C.wiredArmCondition_eq_cylinder_inter hB hF J
  have hMe₁ : MeasurableSet (C.insideRecordAttached c A I) := (Set.to_countable _).measurableSet
  have hMe₂ : MeasurableSet (C.insideRecordAttached c B J) := (Set.to_countable _).measurableSet
  have hT := C.measurableSet_exteriorContinuation c F
  have hMeG : MeasurableSet G := by
    unfold G
    rw [hEqG]
    exact (hMe₂.preimage (measurePreserving_readColors _ p).measurable).inter
      (hT.preimage (measurePreserving_readColors _ p).measurable)
  have hMeE : MeasurableSet E := by
    unfold E
    rw [hEqE]
    exact (hMe₁.preimage (measurePreserving_readColors _ p).measurable).inter
      (hT.preimage (measurePreserving_readColors _ p).measurable)
  rw [hEqE] at hI
  rw [hEqG] at hJ
  obtain ⟨γ,hProb,hFirst,hSecond,hAgree⟩ := conditional_two_block_coupling (C.filled c) p hMe₁ hMe₂ hT hI hJ
  change MeasurePreserving Prod.fst γ ((siteLaw p)[|readColors (C.filled c) ⁻¹' C.insideRecordAttached c A I ∩
    readColors (C.strictExterior c) ⁻¹' C.exteriorContinuation c F]) at hFirst
  change MeasurePreserving Prod.snd γ ((siteLaw p)[|readColors (C.filled c) ⁻¹' C.insideRecordAttached c B J ∩
    readColors (C.strictExterior c) ⁻¹' C.exteriorContinuation c F]) at hSecond
  rw [← hEqE] at hFirst
  rw [← hEqG] at hSecond
  have hL : ∀ᵐ q ∂γ, q.1 ∈ E :=
    hFirst.quasiMeasurePreserving.ae (ae_cond_mem (μ := μ) hMeE)
  have hR : ∀ᵐ q ∂γ, q.2 ∈ G :=
    hSecond.quasiMeasurePreserving.ae (ae_cond_mem (μ := μ) hMeG)
  refine ⟨γ,hProb,hFirst,hSecond,?_⟩
  filter_upwards [hAgree,hL,hR] with q he hle hre
  have hOp₁ : C.vertices ⊆ openSites q.1 := hle.1.2
  have hOp₂ : C.vertices ⊆ openSites q.2 := hre.1.2
  refine ⟨?_,hOp₁,hOp₂⟩
  intro a ha
  by_cases ht : a ∈ C.vertices
  · exact (hOp₁ ht).trans (hOp₂ ht).symm
  · exact he (show a ∈ (C.filled c)ᶜ from fun h => h.elim ha ht)

end LatticeCycle

#print axioms conditional_two_block_coupling
#print axioms LatticeCycle.conditional_common_circuit_coupling

end KiwiLean.R404.Triangular
