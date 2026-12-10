import KiwiLean.Nill.Wave1_1FaceVolume

open Set MeasureTheory
namespace KiwiLean.Wave1_1

theorem zero_dimensional_model_volume {count : ℕ → ℕ}
    (M : StandardLatticeModel 0 count) : M.vol = 1 := by
  obtain ⟨a,ha⟩ := M.nonempty
  have hP : convexHull ℝ (M.vertices : Set (Fin 0 → ℝ)) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Subsingleton.elim x a]
    exact subset_convexHull ℝ _ ha
  rw [StandardLatticeModel.vol,hP,measureReal_def,Measure.volume_pi_eq_dirac 0]
  simp

end KiwiLean.Wave1_1
