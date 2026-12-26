import KiwiLean.R404.Dec26RecenterWidth

/-! The lifted angle is order preserving on the whole closed circle cut
at its marked starting point. This controls every exposed edge midpoint
in a translated percolation painting, not only its two endpoints. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead.Recenter
open Real Set
noncomputable section

@[simp] theorem width_zero (a z:ℂ) : width a z 0=0 := by simp [width]
@[simp] theorem width_full (a z:ℂ) : width a z (2*π)=2*π := by simp [width]
theorem width_add (a z : ℂ) (s t:ℝ) :
    width a z (s+t)=width a z s+width a (z*circle s) t := by
  simp only [width,circle_plus,mul_assoc]
  ring

theorem width_Ioc {a z:ℂ} (ha:‖a‖<1) (hz:‖z‖=1) {t:ℝ} (h:t∈Ioc 0 (2*π)) :
    width a z t ∈ Ioc 0 (2*π) := by
  rcases h.2.eq_or_lt with rfl|st
  · simpa only [width_full,mem_Ioc] using h
  have b := width_between ha hz h.1 st
  exact ⟨b.1,b.2.le⟩

theorem width_strict {a z:ℂ} (ha:‖a‖<1) (hz:‖z‖=1) :
    StrictMonoOn (width a z) (Icc 0 (2*π)) := by
  intro s hs t ht lt
  have u : ‖z*circle s‖=1 := by rw [norm_mul,hz,circle_unit,one_mul]
  have ok := (width_Ioc ha u (t:=t-s) ⟨sub_pos.mpr lt,sub_le_iff_le_add.mpr
    (by linarith only [ht.2,hs.1])⟩).1
  have eq := width_add a z s (t-s)
  rw [add_sub_cancel] at eq
  linarith

#print axioms width_strict
end
end KiwiLean.R404.Triangular.Drive.ArcRead.Recenter
