import KiwiLean.R033.TwinReplacement

/-! Recover single-experiment probabilities from limits on two independent copies. A vanishing limiting denominator is harmless. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem second_of_twin {X : Type} [MeasurableSpace X] (V : ℕ → Measure X)
    [∀ n, IsProbabilityMeasure (V n)] (A : ℕ → Set X) (E : Set X)
    {c b : ℝ} (p : Tendsto (fun n => ((V n).prod (V n)).real (A n ×ˢ A n)) atTop (𝓝 c))
    (q : Tendsto (fun n => ((V n).prod (V n)).real ((A n ×ˢ A n) ∩ (univ ×ˢ E)))
      atTop (𝓝 b)) :
    ∃ a : ℝ, Tendsto (fun n => (V n).real (A n ∩ E)) atTop (𝓝 a) := by
  have t : Tendsto (fun n => (V n).real (A n)) atTop (𝓝 (sqrt c)) := by
    refine p.sqrt.congr fun n => ?_
    rw [measureReal_prod_prod,Real.sqrt_mul_self measureReal_nonneg]
  by_cases z : sqrt c = 0
  · rw [z] at t
    exact ⟨0,squeeze_zero (fun _ => measureReal_nonneg)
      (fun _ => measureReal_mono inter_subset_left) t⟩
  refine ⟨b / sqrt c,(q.div t z).congr' ?_⟩
  filter_upwards [t.eventually_ne z] with n hn
  simp only [Pi.div_apply]
  rw [Set.prod_inter_prod,inter_univ,measureReal_prod_prod,mul_div_cancel_left₀ _ hn]

theorem secondInitial_recover {k : ℕ} {S : Set (DyadicWorld F)} (ms : InitialMark F k S) :
    InitialMark (secondBrown F) k (secondRecover F ⁻¹' S) := by
  refine ⟨secondRecover_meas F ms.1,?_⟩
  intro x y he
  exact ms.2 _ _ fun i hi => by simp only [secondRecover,he i hi]

theorem twin_mark_mass (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (L η : ℝ) (n : ℕ) {S : Set (DyadicWorld F)} (ms : MeasurableSet S)
    {A : Set (Fin 3 → DyadicWorld (secondBrown F))} (ma : MeasurableSet A) :
    let T := secondRecover F ⁻¹' S
    let E := firstWorlds F ⁻¹' (S ×ˢ S)
    (terminalConditional (secondBrown F) (secondLaw F W) L η n).real
      ((firstWorlds (secondBrown F) ⁻¹' (T ×ˢ T)) ∩ A) =
      (twinConditional F W L η n).real ((univ ×ˢ E) ∩ (twinLift F ⁻¹' A)) := by
  intro T E
  have mt : MeasurableSet T := secondRecover_meas F ms
  have me : MeasurableSet (firstWorlds (secondBrown F) ⁻¹' (T ×ˢ T)) :=
    (measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (1 : Fin 3)) (mt.prod mt)
  have eq : twinLift F ⁻¹' (firstWorlds (secondBrown F) ⁻¹' (T ×ˢ T)) = univ ×ˢ E := by
    ext z
    change z.2 ∈ E ↔ True ∧ z.2 ∈ E
    simp
  have p := (twinLift_cond W L η n).measure_preimage (me.inter ma).nullMeasurableSet
  rw [preimage_inter,eq] at p
  exact congrArg ENNReal.toReal p.symm

#print axioms second_of_twin
end KiwiLean.R033
