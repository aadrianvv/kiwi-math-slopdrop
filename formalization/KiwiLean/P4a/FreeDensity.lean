import KiwiLean.P4a.ProjectionLimit
import KiwiLean.P4a.StateProjection

/-! Strictly positive square-integrable densities for the actual unconditioned
joint law of the endpoint states. All retained indices are countable, not
just the coordinates of a fixed truncation. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Matrix Real Finset Isonormal
noncomputable section

variable {ι κ Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H a w s t : ℝ}

def endpointLaw (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (u : ι → Causal) (s t : ℝ) :=
  P.map (fun ω ↦ (state J u s ω,state J u (s+t) ω))

instance [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (u : ι → Causal) (s t : ℝ) :
    IsProbabilityMeasure (endpointLaw J u s t) := by
  unfold endpointLaw
  infer_instance

theorem restrict_endpoints {u : ι → Causal} {e : κ → ι} {ρ : Measure (κ ⊕ κ → ℝ)}
    (h : HasLaw (fun ω ↦ Sum.elim (state J u s ω ∘ e) (state J u (s+t) ω ∘ e)) ρ P) :
    HasLaw (pairRestrict e) ρ (endpointLaw J u s t) := by
  refine ⟨(pairRestrict_meas _).aemeasurable,?_⟩
  rw [endpointLaw,Measure.map_map (pairRestrict_meas e)
    ((state_meas J u s).prodMk (state_meas J u (s+t)))]
  exact h.map_eq

variable [IsProbabilityMeasure P]

theorem ordinary_density (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H ≤ 1/2) (s : ℝ) (ht : 0 < t) :
    EquivalentL2 ((noise ℕ).prod (noise ℕ)) (endpointLaw J (ordinaryState h₀ h₁) s t) := by
  refine projected_equivalence (κ := fun n ↦ ↥(range n))
    (fun _ ↦ Subtype.val) (fun n ↦ ordinaryProjected H t (range n)) ?_ ?_ ?_ ?_
    (fun n ↦ ordinary_posDef h₀ h₁ ht _) (fun n ↦ ordinary_det_le_one h₀ h₁ ht _) ?_ ?_
  · intro n m hnm i
    exact ⟨⟨i.val,range_mono hnm i.property⟩,rfl⟩
  · intro i
    exact ⟨i+1,⟨i,mem_range.mpr (Nat.lt_succ_self _)⟩,rfl⟩
  · exact fun _ ↦ base_projection Subtype.val_injective
  · exact fun n ↦ restrict_endpoints (ordinary_endpoints hJ h₀ h₁ s ht (range n))
  · obtain ⟨C,hC,hb⟩ := Finite.ordinary_l2 h₀ h₁ ht
    exact ⟨C,hC,fun n ↦ hb (range n)⟩
  · obtain ⟨c,δ,hc,hδ,hb⟩ := ordinary_expansion h₀ h₁ ht
    exact ⟨c,δ,hc,hδ,fun n ↦ hb (range n)⟩

theorem mixed_density (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w)
    (s : ℝ) (ht : 0 < t) :
    EquivalentL2 ((noise (ℕ ⊕ Unit)).prod (noise (ℕ ⊕ Unit)))
      (endpointLaw J (mixedState h₀ h₁ ha ha' hw) s t) := by
  refine projected_equivalence (κ := fun n ↦ ↥(range n) ⊕ Unit)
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
  · obtain ⟨C,hC,hb⟩ := Finite.projected_l2 h₀ h₁ ha ha' hw ht
    exact ⟨C,hC,fun n ↦ hb (range n)⟩
  · obtain ⟨c,δ,hc,hδ,hb⟩ := projected_expansion h₀ h₁ ha ha' hw ht
    exact ⟨c,δ,hc,hδ,fun n ↦ hb (range n)⟩

#print axioms ordinary_density
#print axioms mixed_density
end
end KiwiLean.P4a
