import KiwiLean.P5d.AllRadii
import KiwiLean.P5d.AttainedExponent

/-! For every positive definite covariance a single compact strict
restriction attains both maxima, for strict and weak restrictions alike.
Here upper Minkowski dimension uses all positive radii. -/
namespace KiwiLean.P5d
open MeasureTheory
open scoped ENNReal
noncomputable section

theorem dimension_maxima {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hd : 2 ≤ d) (hs : M.PosDef) :
    ∀ᵐ f : WalkPath d ∂(wiener M : Measure (WalkPath d)),
      ∃ T : Set (↥unitInterval), IsCompact T ∧ T.Nonempty ∧
      (∀ r : Fin d, StrictMonoOn (fun t ↦ f t r) T) ∧ MonotoneOn f T ∧
      dimH T = ENNReal.ofReal (gamma (wiener M)) ∧
      upperMinkowski T = ENNReal.ofReal (gamma (wiener M)) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval),
        (∀ r : Fin d, StrictMonoOn (fun t ↦ f t r) E) ∧ dimH E = v}
        (ENNReal.ofReal (gamma (wiener M))) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ dimH E = v}
        (ENNReal.ofReal (gamma (wiener M))) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval),
        (∀ r : Fin d, StrictMonoOn (fun t ↦ f t r) E) ∧ upperMinkowski E = v}
        (ENNReal.ofReal (gamma (wiener M))) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ upperMinkowski E = v}
        (ENNReal.ofReal (gamma (wiener M))) := by
  have ha := ((stream_iid M).attained_exponent hd hs
    (stream_covariance hs.posSemidef)).2.2.2
  filter_upwards [ha,(wiener_spec M).ae_upperMinkowski] with f hf hu
  obtain ⟨T,hc,hn,ht,hh,hs₁,hw₁⟩ := hf
  have hm : MonotoneOn f T := fun _ hx _ hy hxy r ↦ (ht r).monotoneOn hx hy hxy
  have hb : upperMinkowski T = ENNReal.ofReal (gamma (wiener M)) :=
    (hu T hm).2.antisymm (hh.symm.trans_le (hu T hm).1)
  rw [hh] at hs₁ hw₁
  refine ⟨T,hc,hn,ht,hm,hh,hb,hs₁,hw₁,⟨⟨T,ht,hb⟩,?_⟩,⟨⟨T,hm,hb⟩,?_⟩⟩
  · rintro _ ⟨E,hE,rfl⟩
    exact (hu E (fun _ hx _ hy hxy r ↦ (hE r).monotoneOn hx hy hxy)).2
  rintro _ ⟨E,hE,rfl⟩
  exact (hu E hE).2

#print axioms dimension_maxima
end
end KiwiLean.P5d