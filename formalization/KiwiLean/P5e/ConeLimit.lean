import KiwiLean.P5e.ConeApprox

/-! The two continuous stopping estimates. Neither invokes conformal
invariance nor assumes any stochastic theorem at a random time. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ → Plane} {s : ℝ} (b : ℂ)
    (hs : 0 < s) (hu : s < 1)
    (hX : ∀ ω, Continuous (X ω))
    (hG : ∀ N : ℕ, 0 < N → GaussianMesh (N:ℝ)⁻¹ N (sample N ∘ X) μ)
include hs hu hX hG

theorem escape_upper :
    μ.real {ω | Escapes (track s b (X ω))} ≤ 8*s^p := by
  refine eventual_bound (U := fun n ↦ {ω | Clear ((n:ℝ)⁻¹) (track s b (X ω))})
    (fun ω hw ↦ Escapes.eventually hw (track_cont (hX ω) s b)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨A⟩ := Game.exists_game hs hu (by positivity : 0 < (n:ℝ)⁻¹) b
  refine eventual_bound (U := fun N ↦ {ω | A.radius (sample N (X ω)) N})
    (fun ω hw ↦ A.clear_radius (hX ω) hw) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact A.mesh_upper (hG N hN)

theorem landing_lower :
    s^p/4 ≤ μ.real {ω | Lands (track s b (X ω))} +
      μ.real {ω | ‖track s b (X ω) 1‖ ≤ 1/2} := by
  let S := {ω | Lands (track s b (X ω))} ∪ {ω | ‖track s b (X ω) 1‖ ≤ 1/2}
  let ε := s^p/4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨A⟩ := Game.exists_game hs hu he b
  have hh : μ.real Sᶜ ≤ 1-ε := by
    refine eventual_bound (U := fun N ↦ {ω | A.favorable (sample N (X ω)) N}ᶜ)
      (fun ω hw ↦ A.favorable_lands (hX ω) hw) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hm : MeasurableSet {ω | A.favorable (sample N (X ω)) N} :=
      (A.favorable_meas N).preimage (hG N hN).meas
    rw [measureReal_compl hm,probReal_univ]
    exact sub_le_sub_left (A.mesh_lower (hG N hN) he le_rfl) _
  have hi := measureReal_union_le (μ := μ) S Sᶜ
  rw [Set.union_compl_self,probReal_univ] at hi
  refine le_trans (show ε ≤ μ.real S by linarith only [hh,hi]) (measureReal_union_le _ _)

#print axioms escape_upper
#print axioms landing_lower
end
end KiwiLean.P5e.Wedge