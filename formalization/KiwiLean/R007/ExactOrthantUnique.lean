import KiwiLean.R007.ExactQuarterLayer

/-! Upper orthants of the tolerance, sum and oriented difference
determine a finite measure. The transformation of the last two marks
is inverted only after comparing the pushforwards. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal NNReal Topology

private theorem extend_ray {α : Type} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (mf : Measurable f) (C : Set α)
    (h : ∀ t : ℝ, μ (f ⁻¹' Ici t ∩ C) = ν (f ⁻¹' Ici t ∩ C))
    {S : Set ℝ} (hs : MeasurableSet S) :
    μ (f ⁻¹' S ∩ C) = ν (f ⁻¹' S ∩ C) := by
  have eq : (μ.restrict C).map f = (ν.restrict C).map f := by
    apply Measure.ext_of_Ici
    intro t
    rw [Measure.map_apply mf measurableSet_Ici, Measure.map_apply mf measurableSet_Ici,
      Measure.restrict_apply (mf measurableSet_Ici),Measure.restrict_apply (mf measurableSet_Ici)]
    exact h t
  have v := congrArg (fun m : Measure ℝ => m S) eq
  simpa only [Measure.map_apply mf hs,Measure.restrict_apply (mf hs)] using v

theorem low_orthant_ext {μ ν : Measure LowTriple} [IsFiniteMeasure μ]
    (h : ∀ r s d : ℝ, μ (lowOrthant r s d) = ν (lowOrthant r s d)) : μ = ν := by
  let f := fun z : LowTriple => (z.1,z.2.1 + z.2.2,z.2.1 - z.2.2)
  let g := fun z : LowTriple => (z.1,(z.2.1 + z.2.2)/2,(z.2.1 - z.2.2)/2)
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have inv : g ∘ f = id := by
    funext z
    dsimp [g,f]
    ext <;> simp
  have eq : μ.map f = ν.map f := by
    apply Measure.ext_prod₃
    intro A B C ma mb mc
    rw [Measure.map_apply mf (ma.prod (mb.prod mc)), Measure.map_apply mf (ma.prod (mb.prod mc))]
    let X := fun z => (f z).1
    let Y := fun z => (f z).2.1
    let Z := fun z => (f z).2.2
    have boxes (a b c : Set ℝ) :
        f ⁻¹' (a ×ˢ b ×ˢ c) = X ⁻¹' a ∩ (Y ⁻¹' b ∩ Z ⁻¹' c) := rfl
    rw [boxes]
    refine extend_ray (μ:=μ) (ν:=ν) mf.fst (Y ⁻¹' B ∩ Z ⁻¹' C) (fun r => ?_) ma
    rw [inter_left_comm]
    refine extend_ray (μ:=μ) (ν:=ν) mf.snd.fst (X ⁻¹' Ici r ∩ Z ⁻¹' C) (fun s => ?_) mb
    rw [inter_left_comm, ← inter_assoc, inter_comm]
    refine extend_ray (μ:=μ) (ν:=ν) mf.snd.snd (X ⁻¹' Ici r ∩ Y ⁻¹' Ici s) (fun d => ?_) mc
    rw [inter_comm,inter_assoc]
    exact h r s d
  have v := congrArg (Measure.map g) eq
  simpa only [Measure.map_map mg mf,inv,Measure.map_id] using v

#print axioms low_orthant_ext
end KiwiLean.R007.BlockFourier.MacroBridge
