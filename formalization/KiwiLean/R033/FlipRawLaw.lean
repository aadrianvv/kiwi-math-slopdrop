import KiwiLean.R033.FlipRaw

/-! Probability laws and error bounds after reflecting only the sampled coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem flipRaw_prob (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W] :
    IsProbabilityMeasure (W.map (flipRaw F)) :=
  ⟨by rw [Measure.map_apply (flipRaw_meas _) MeasurableSet.univ]; simp⟩

theorem flipRaw_noise (W : Measure (DyadicWorld F))
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (i : ℕ) : MeasurePreserving (fun w : DyadicWorld F => (w i).1)
      (W.map (flipRaw F)) (F.μ.prod F.μ) := by
  refine ⟨(measurable_pi_apply i).fst,?_⟩
  rw [Measure.map_map (measurable_pi_apply i).fst (flipRaw_meas _)]
  exact (noise i).map_eq

theorem flipRaw_raw (ν : Measure ℝ) [IsProbabilityMeasure ν] (W : Measure (DyadicWorld F))
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν))) :
    MeasurePreserving (ordinaryPhysicalStream F) (W.map (flipRaw F))
      (Measure.infinitePi (fun _ : ℕ => ν.map (fun x => -x))) := by
  refine ⟨raw.measurable,?_⟩
  let g := fun x : ℕ → ℝ => fun i => -x i
  have mg : Measurable g := measurable_id.neg
  have eq : ordinaryPhysicalStream F ∘ flipRaw F = g ∘ ordinaryPhysicalStream F :=
    funext fun z => funext (flipRaw_stream F z)
  rw [Measure.map_map raw.measurable (flipRaw_meas _),eq,←Measure.map_map mg raw.measurable,raw.map_eq]
  exact Measure.infinitePi_map_pi _ (f:=fun _ x => -x) (fun _ => measurable_id.neg)

theorem flipRaw_price (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (n : ℕ) (L η : ℝ) (D : Set (Fin 3 → DyadicWorld F)) :
    let V := Measure.pi fun _ : Fin 3 => W.map (flipRaw F)
    let E := symmetricSecondEvent F (terminalCut n) L η
    (secondConditional F W L η n).real ((fun z => flipRaw F ∘ z) ⁻¹' D) ≤
      V.real (E ∩ D) / V.real E := by
  intro V E
  let : IsProbabilityMeasure (W.map (flipRaw F)) := flipRaw_prob W
  let U := Measure.pi fun _ : Fin 3 => W
  let f := fun z : Fin 3 → DyadicWorld F => flipRaw F ∘ z
  have mf : Measurable f :=
    Measurable.of_eval fun i => (flipRaw_meas F).comp (measurable_pi_apply i)
  have pres : MeasurePreserving f U V := ⟨mf,Measure.pi_map_pi
    (f:=fun _ => flipRaw F) (fun _ => (flipRaw_meas F).aemeasurable)⟩
  have me : MeasurableSet E := symmetricSecond_meas ..
  have inv : f ⁻¹' E = E := by ext; rfl
  have eq : U.real E = V.real E := by
    conv_lhs => rw [←inv]
    exact congrArg ENNReal.toReal (pres.measure_preimage me.nullMeasurableSet)
  have le : U.real (E ∩ f ⁻¹' D) ≤ V.real (E ∩ D) := by
    apply ENNReal.toReal_mono (measure_ne_top V (E ∩ D))
    have h := Measure.le_map_apply (μ:=U) mf.aemeasurable (E ∩ D)
    rwa [pres.map_eq,preimage_inter,inv] at h
  change (ProbabilityTheory.cond U E).real (f ⁻¹' D) ≤ _
  refine le_trans ?_ (div_le_div_of_nonneg_right le measureReal_nonneg)
  rw [←eq,measureReal_def,cond_apply me,ENNReal.toReal_mul,ENNReal.toReal_inv]
  simp only [measureReal_def,div_eq_mul_inv,mul_comm,le_refl]

#print axioms flipRaw_price
end KiwiLean.R033
