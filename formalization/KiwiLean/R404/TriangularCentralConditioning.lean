import KiwiLean.R404.TriangularArmTranslation

/-! R404: paste a finite central conditional coupling into the actual
wired interior with identical exterior colors. The second marginal
is exactly the full interior law conditioned on the lifted central
shield event, so its density cost is the inverse shield probability. -/

noncomputable section

open Set MeasureTheory Filter Function ProbabilityTheory
open scoped ENNReal Classical BigOperators ProbabilityTheory

namespace KiwiLean.R404

/-- Extend a coupling on one product coordinate using a single shared
sample of the other coordinate, then merge the two halves. -/
theorem extend_core_conditioned_coupling
    {α A B : Type*} [MeasurableSpace α] [MeasurableSpace A] [MeasurableSpace B]
    [Countable α] [MeasurableSingletonClass α]
    {μ : Measure α} {ν : Measure A} [IsProbabilityMeasure ν]
    {ω : Measure B} [IsProbabilityMeasure ω] (e : α ≃ᵐ A × B)
    (he : MeasurePreserving e μ (ν.prod ω)) {T : Set A} (hT : MeasurableSet T)
    (γ : Measure (A × A)) [IsProbabilityMeasure γ]
    (hfirst : Measure.map Prod.fst γ = ν) (hsecond : Measure.map Prod.snd γ = ν[|T])
    {P : A × A → Prop} (hP : ∀ᵐ w ∂γ, P w) :
    ∃ Γ : Measure (α × α), IsProbabilityMeasure Γ ∧ Measure.map Prod.fst Γ = μ ∧
      Measure.map Prod.snd Γ = μ[|e ⁻¹' (T ×ˢ univ)] ∧
      ∀ᵐ w ∂Γ, P ((e w.1).1,(e w.2).1) ∧ (e w.1).2 = (e w.2).2 := by
  let f (z : (A × A) × B) : α × α :=
    (e.symm (z.1.1,z.2),e.symm (z.1.2,z.2))
  have hf : Measurable f :=
    (e.symm.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (e.symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let Γ := (γ.prod ω).map f
  refine ⟨Γ,(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hf]
    change (γ.prod ω).map (e.symm ∘ Prod.map Prod.fst id) = μ
    rw [← Measure.map_map e.symm.measurable (measurable_fst.prodMap measurable_id),
      ← Measure.map_prod_map _ _ measurable_fst measurable_id, hfirst, Measure.map_id]
    exact (MeasurePreserving.symm e he).map_eq
  · rw [Measure.map_map measurable_snd hf]
    change (γ.prod ω).map (e.symm ∘ Prod.map Prod.snd id) = _
    rw [← Measure.map_map e.symm.measurable (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map _ _ measurable_snd measurable_id, hsecond, Measure.map_id]
    have hc := measurePreserving_cond_preimage he (hT.prod MeasurableSet.univ)
    rw [cond_prod_exterior] at hc
    exact (MeasurePreserving.symm e hc).map_eq
  · apply (ae_map_iff hf.aemeasurable (Set.to_countable _).measurableSet).mpr
    have hmp := measurePreserving_fst (μ := γ) (ν := ω)
    have hP' : ∀ᵐ z ∂γ.prod ω, P z.1 := by
      apply ae_of_ae_map measurable_fst.aemeasurable
      rwa [hmp.map_eq]
    exact hP'.mono fun z hz => by simpa [f] using hz

namespace Triangular.ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

abbrev CoreSite (i : ι) (D : Set Site) := {u : G.interior i // u.val ∈ D}

def coreLaw (i : ι) (D : Set Site) (p : Set.Icc (0 : ℝ) 1) :
    Measure (G.CoreSite i D → Bool) :=
  Measure.infinitePi (fun _ : G.CoreSite i D => bernoulliMeasure true false p)

instance (i : ι) (D : Set Site) (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (G.coreLaw i D p) := by
  unfold coreLaw
  infer_instance

/-- All edge exits from the shield must hit a closed bit in the
resampled core itself. This event only reads those central bits. -/
def coreShield (i : ι) (D : Set Site) (A : Finset Site) : Set (G.CoreSite i D → Bool) :=
  {b | ∃ S : Set Site, (A : Set Site) ⊆ S ∧ Disjoint S (G.boundary i) ∧
    ∀ x ∈ S, ∀ y ∉ S, adjacent x y →
      ∃ (hi : y ∈ G.interior i) (hd : y ∈ D), b ⟨⟨y,hi⟩,hd⟩ = false}

theorem measurableSet_coreShield {i : ι} (hfin : (G.interior i).Finite) (D : Set Site)
    (A : Finset Site) : MeasurableSet (G.coreShield i D A) := by
  let _ : Finite (G.interior i) := hfin.to_subtype
  exact (Set.to_countable _).measurableSet

theorem coreShield_downward {i : ι} {D : Set Site} {A : Finset Site} {a b : G.CoreSite i D → Bool}
    (h : ∀ u, b u = true → a u = true) (ha : a ∈ G.coreShield i D A) :
    b ∈ G.coreShield i D A := by
  obtain ⟨S,hA,hB,hgate⟩ := ha
  refine ⟨S,hA,hB,?_⟩
  intro x hx y hy he
  obtain ⟨hi,hd,hclosed⟩ := hgate x hx y hy he
  refine ⟨hi,hd,?_⟩
  cases hb : b ⟨⟨y,hi⟩,hd⟩
  · rfl
  · exact (Bool.noConfusion (hclosed.symm.trans (h _ hb)))

/-- An actual site-product interior coupling is derived from the
finite central conditional coupling. Positivity of the shield
probability pays the exact density cost, with no second-marginal
domination or agreement assumed for the full interior. -/
theorem exists_resampling_of_coreShield_coupling {i : ι} (hfin : (G.interior i).Finite)
    (D : Set Site) (A : Finset Site) (p : Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 < c) (hprob : c ≤ (G.coreLaw i D p).real (G.coreShield i D A))
    (γ : Measure ((G.CoreSite i D → Bool) × (G.CoreSite i D → Bool))) [IsProbabilityMeasure γ]
    (hfirst : Measure.map Prod.fst γ = G.coreLaw i D p)
    (hsecond : Measure.map Prod.snd γ = (G.coreLaw i D p)[|G.coreShield i D A])
    (hmon : ∀ᵐ w ∂γ, ∀ u, w.2 u = true → w.1 u = true) :
    ∃ Γ : Measure ((G.interior i → Bool) × (G.interior i → Bool)),
      IsProbabilityMeasure Γ ∧ Measure.map Prod.fst Γ = G.interiorLaw i p ∧
      Measure.map Prod.snd Γ ≤ ENNReal.ofReal (1/c) • G.interiorLaw i p ∧
      (∀ᵐ w ∂Γ, ∀ a : G.interior i, a.val ∉ D → w.1 a = w.2 a) ∧
      (∀ᵐ w ∂Γ, ∀ a, w.2 a = true → w.1 a = true) ∧
      (∀ᵐ w ∂Γ, G.ClosedShield i w.2 A) := by
  let _ : Fintype (G.interior i) := hfin.fintype
  let μ := G.interiorLaw i p
  let ν := G.coreLaw i D p
  let P (u : G.interior i) := u.val ∈ D
  let ω := Measure.infinitePi (fun _ : {u : G.interior i // ¬ P u} => bernoulliMeasure true false p)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : G.interior i => Bool) P
  let T := G.coreShield i D A
  have he : MeasurePreserving e μ (ν.prod ω) := by
    unfold μ ν ω interiorLaw coreLaw
    rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : G.interior i => bernoulliMeasure true false p) P
  have hT : MeasurableSet T := G.measurableSet_coreShield hfin D A
  have ht_c : ∀ᵐ w ∂γ, w.2 ∈ T := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [hsecond]
    exact ae_cond_mem hT
  have hgood : ∀ᵐ w ∂γ, (∀ a, w.2 a = true → w.1 a = true) ∧ w.2 ∈ T :=
    hmon.and ht_c
  obtain ⟨Γ,hΓ,hf,hs,hh⟩ := extend_core_conditioned_coupling e he hT γ hfirst hsecond hgood
  let U := e ⁻¹' (T ×ˢ univ)
  have hunit : ω.real univ = 1 := by simp
  have hU : c ≤ μ.real U := by
    unfold U
    rw [← map_measureReal_apply e.measurable (hT.prod MeasurableSet.univ), he.map_eq,
      measureReal_prod_prod, hunit, mul_one]
    exact hprob
  have hdens : μ[|U] ≤ ENNReal.ofReal (1/c) • μ := by
    simpa only [Measure.map_id] using
      (conditional_pushforward_density_of_real_lower (f := id) measurable_id hc hU)
  refine ⟨Γ,hΓ,hf, hs.trans_le hdens,?_,?_,?_⟩
  · exact hh.mono fun w h a ha => congrFun h.2 ⟨a,ha⟩
  · exact hh.mono fun w h a ha => by
      by_cases hD : a.val ∈ D
      · exact h.1.1 ⟨a,hD⟩ ha
      · exact (congrFun h.2 ⟨a,hD⟩).trans ha
  · refine hh.mono fun w h => ?_
    obtain ⟨S,hA,hB,hgate⟩ := h.1.2
    refine ⟨S,hA,hB,?_⟩
    intro x hx y hy hxy
    obtain ⟨hi,hd,hblocked⟩ := hgate x hx y hy hxy
    exact ⟨hi,hblocked⟩

#print axioms coreShield_downward
#print axioms exists_resampling_of_coreShield_coupling

end Triangular.ReservoirGeometry
end KiwiLean.R404
