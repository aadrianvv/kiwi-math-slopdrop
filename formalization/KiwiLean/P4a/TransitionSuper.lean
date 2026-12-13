import KiwiLean.P4a.SuperProjection
import KiwiLean.P4a.PairedDensity

/-! For every fixed positive separation, the actual free joint law of
the endpoint states has an Lᵖ density for some p > 2. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Matrix Real Finset Isonormal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H a w s t : ℝ}

section
variable {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem ordinary_super (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H ≤ 1/2) (s : ℝ) (ht : 0 < t) :
    SuperDensity ((noise ℕ).prod (noise ℕ)) (endpointLaw J (ordinaryState h₀ h₁) s t) := by
  refine projected_super (κ := fun n ↦ ↥(range n))
    (fun _ ↦ Subtype.val) (fun n ↦ ordinaryProjected H t (range n)) ?_ ?_ ?_ ?_
    (fun n ↦ ordinary_posDef h₀ h₁ ht _) (fun n ↦ ordinary_det_le_one h₀ h₁ ht _) ?_ ?_
  · intro n m hnm i
    exact ⟨⟨i.val,range_mono hnm i.property⟩,rfl⟩
  · intro i
    exact ⟨i+1,⟨i,mem_range.mpr (Nat.lt_succ_self _)⟩,rfl⟩
  · exact fun _ ↦ base_projection Subtype.val_injective
  · exact fun n ↦ restrict_endpoints (ordinary_endpoints hJ h₀ h₁ s ht (range n))
  · obtain ⟨C,hC,hb⟩ := ordinary_det_uniform h₀ h₁ ht
    exact ⟨C,hC,fun n ↦ hb (range n)⟩
  · obtain ⟨c,δ,hc,hδ,hb⟩ := ordinary_expansion h₀ h₁ ht
    exact ⟨c,δ,hc,hδ,fun n ↦ hb (range n)⟩

theorem mixed_super (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w)
    (s : ℝ) (ht : 0 < t) :
    SuperDensity ((noise (ℕ ⊕ Unit)).prod (noise (ℕ ⊕ Unit)))
      (endpointLaw J (mixedState h₀ h₁ ha ha' hw) s t) := by
  refine projected_super (κ := fun n ↦ ↥(range n) ⊕ Unit)
    (fun n ↦ mixedIndex (range n)) (fun n ↦ projected H a w t (range n)) ?_ ?_ ?_ ?_
    (fun n ↦ projected_posDef h₀ h₁ ha ha' hw ht _)
    (fun n ↦ projected_det_le_one h₁ ht a w _) ?_ ?_
  · rintro n m hnm (i|i)
    · exact ⟨.inl ⟨i.val,range_mono hnm i.property⟩,rfl⟩
    · exact ⟨.inr i,rfl⟩
  · rintro (i|i)
    · exact ⟨i+1,.inl ⟨i,mem_range.mpr (Nat.lt_succ_self _)⟩,rfl⟩
    · exact ⟨0,.inr i,rfl⟩
  · intro n
    apply base_projection
    rintro (i|i) (j|j) <;> simp [mixedIndex]
  · exact fun n ↦ restrict_endpoints (mixed_endpoints hJ h₀ h₁ ha ha' hw s ht (range n))
  · obtain ⟨C,hC,hb⟩ := projected_det_uniform h₀ h₁ ha ha' hw ht
    exact ⟨C,hC,fun n ↦ hb (range n)⟩
  · obtain ⟨c,δ,hc,hδ,hb⟩ := projected_expansion h₀ h₁ ha ha' hw ht
    exact ⟨c,δ,hc,hδ,fun n ↦ hb (range n)⟩

end

variable {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem paired_super (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 1/2 < H) (h₁ : H < 1) (s : ℝ) (ht : 0 < t) :
    SuperDensity (pairedNoise.prod pairedNoise)
      (P.map (fun ω ↦ (pairedState J h₀ h₁ s ω,pairedState J h₀ h₁ (s+t) ω))) := by
  have hp : 0 < H := by linarith
  let L := state (J.comp driveL) (leftModes h₀ h₁)
  let R := state (J.comp driveR) (rightModes h₀ h₁)
  let X := fun ω ↦ (L s ω,L (s+t) ω)
  let Y := fun ω ↦ (R s ω,R (s+t) ω)
  have mx : Measurable X := (state_meas _ _ _).prodMk (state_meas _ _ _)
  have my : Measurable Y := (state_meas _ _ _).prodMk (state_meas _ _ _)
  have hi : IndepFun X Y P := (states_indep hJ (leftModes h₀ h₁) (rightModes h₀ h₁)).comp
    ((measurable_pi_apply s).prodMk (measurable_pi_apply (s+t)))
    ((measurable_pi_apply s).prodMk (measurable_pi_apply (s+t)))
  let ρ := noise (ℕ ⊕ Unit)
  have hl : SuperDensity (ρ.prod ρ) (P.map X) :=
    mixed_super (branch_law hJ driveL) h₀ h₁ hp h₁.le (show (0:ℝ) < 1/2 by norm_num) s ht
  have hr : SuperDensity (ρ.prod ρ) (P.map Y) :=
    mixed_super (branch_law hJ driveR) h₀ h₁ (sub_pos.mpr h₁) (sub_le_self 1 hp.le) hp s ht
  have h := hl.paired hr
  rw [← hi.map_prod_eq_prod_map_map mx.aemeasurable my.aemeasurable,
    Measure.map_map (pairShuffle _ _).measurable (mx.prodMk my)] at h
  exact h

#print axioms ordinary_super
#print axioms mixed_super
#print axioms paired_super
end
end KiwiLean.P4a
