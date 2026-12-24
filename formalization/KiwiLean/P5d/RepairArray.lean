import KiwiLean.P5d.Repair

/-! Independent repairs restore the complete product law. For an
observation depending on s coordinates, a union bound charges at
most s times the single-coordinate rejection probability. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical
noncomputable section

variable {E I Ω : Type} [MeasurableSpace E] [Fintype I] [MeasurableSpace Ω]
    {ν μ : Measure E} {ξ : Measure (Bool × E)}
    {G : Set E} {c : ℝ≥0}

def arrayRepair (G : Set E) (x : (I → E) × (I → Bool × E)) :=
  fun i ↦ repair G (x.1 i,x.2 i)

omit [Fintype I] in
theorem arrayRepair_measurable (hg : MeasurableSet G) :
    Measurable (arrayRepair (I := I) G) :=
  measurable_pi_iff.mpr (fun i ↦ (repair_measurable hg).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)))

theorem arrayRepair_law [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hg : MeasurableSet G) (h : (ν.prod ξ).map (repair G) = μ) :
    ((Measure.pi (fun _ : I ↦ ν)).prod (Measure.pi (fun _ : I ↦ ξ))).map
      (arrayRepair G) = Measure.pi (fun _ : I ↦ μ) := by
  let R (x : I → E × (Bool × E)) := fun i ↦ repair G (x i)
  have hr : Measurable R :=
    measurable_pi_iff.mpr (fun i ↦ (repair_measurable hg).comp (measurable_pi_apply i))
  have hp := (measurePreserving_arrowProdEquivProdArrow E (Bool × E) I
    (fun _ ↦ ν) (fun _ ↦ ξ)).symm
  have he : arrayRepair (I := I) G =
      R ∘ (MeasurableEquiv.arrowProdEquivProdArrow E (Bool × E) I).symm := rfl
  rw [he,← Measure.map_map hr hp.measurable,hp.map_eq]
  have hh := Measure.pi_map_pi (μ := fun _ : I ↦ ν.prod ξ) (f := fun _ ↦ repair G)
    (fun _ ↦ (repair_measurable hg).aemeasurable)
  simp only [h] at hh
  exact hh

theorem pi_coordinate_real [IsProbabilityMeasure ν] (i : I)
    {A : Set E} (hA : MeasurableSet A) :
    (Measure.pi (fun _ : I ↦ ν)).real {x | x i ∈ A} = ν.real A := by
  have hh : (Measure.pi (fun _ : I ↦ ν)).map (Function.eval i) = ν := by
    rw [Measure.pi_map_eval]
    simp
  have he : (Measure.pi (fun _ : I ↦ ν)) {x | x i ∈ A} = ν A := by
    exact (Measure.map_apply (measurable_pi_apply i) hA).symm.trans
      (congrArg (fun η' : Measure E ↦ η' A) hh)
  exact congrArg ENNReal.toReal he

theorem source_exception {ρ : Measure Ω}
    [IsProbabilityMeasure ν] {Z : Ω → I → E}
    (hm : Measurable Z) (hlaw : ρ.map Z = Measure.pi (fun _ : I ↦ ν))
    (hg : MeasurableSet G) :
    ρ.real {ω | ¬∀ i, Z ω i ∈ G} ≤ Fintype.card I * ν.real Gᶜ := by
  let A (i : I) := {ω | Z ω i ∈ Gᶜ}
  have he : {ω | ¬∀ i, Z ω i ∈ G} = ⋃ i, A i := by ext; simp [A]
  have hA (i : I) : ρ.real (A i) = ν.real Gᶜ := by
    rw [← pi_coordinate_real i hg.compl,← hlaw]
    exact congrArg ENNReal.toReal (Measure.map_apply hm
      (hg.compl.preimage (measurable_pi_apply i))).symm
  rw [he]
  refine (measureReal_iUnion_fintype_le A).trans_eq ?_
  simp only [hA,sum_const,card_univ,nsmul_eq_mul]

theorem array_survival [IsProbabilityMeasure ξ]
    (hc : ξ.real {z | z.1 = true} = c) {z : I → E} (hz : ∀ i, z i ∈ G)
    (S : Finset I) (hs : (S.card:ℝ)*(1-(c:ℝ)) ≤ 1/2)
    {A : Set (I → Bool × E)}
    (hA : ∀ w, (∀ i ∈ S, arrayRepair G (z,w) i = z i) → w ∈ A) :
    1/2 ≤ (Measure.pi (fun _ : I ↦ ξ)).real A := by
  let U := {t : Bool × E | t.1 = true}
  let D (i : I) := {w : I → Bool × E | w i ∈ Uᶜ}
  have hu : MeasurableSet U := (measurableSet_singleton true).preimage measurable_fst
  have hd : MeasurableSet (⋃ i ∈ S, D i) :=
    S.measurableSet_biUnion (fun i _ ↦ hu.compl.preimage (measurable_pi_apply i))
  have hsub : (⋃ i ∈ S, D i)ᶜ ⊆ A := by
    intro w hw
    apply hA
    intro i hi
    have hh : w i ∈ U := of_not_not fun h ↦ hw (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)
    exact repair_keep (hz i) (w i) hh
  refine le_trans ?_ (measureReal_mono hsub (measure_ne_top _ _))
  rw [probReal_compl_eq_one_sub hd]
  have hh : (Measure.pi (fun _ : I ↦ ξ)).real (⋃ i ∈ S, D i) ≤ 1/2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have he (i : I) : (Measure.pi (fun _ : I ↦ ξ)).real (D i) = 1-(c:ℝ) :=
      (pi_coordinate_real i hu.compl).trans
        ((probReal_compl_eq_one_sub hu).trans (congrArg (1-·) hc))
    simp only [he,sum_const,nsmul_eq_mul]
    exact hs
  linarith only [hh]

#print axioms arrayRepair_law
#print axioms array_survival
end
end KiwiLean.P5d
