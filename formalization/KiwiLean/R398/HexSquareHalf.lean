import KiwiLean.R398.HexSquare

/-! Exact self-dual square crossing probability at criticality.
Neither a positive rectangle-crossing input nor Cardy is used. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

private def flipTranspose : Config → Config := orientConfig true false ∘ flipColors

private theorem flipTranspose_preserves : MeasurePreserving flipTranspose (siteLaw critical) (siteLaw critical) :=
  (measurePreserving_orientConfig true false critical).comp ⟨measurable_flipColors,criticalLaw_map_flip⟩

private theorem square_vertical_transpose {n : ℕ} {ω : Config} :
    (ω ∈ verticalRect 0 0 n n) ↔ (orientConfig true false ω ∈ horizontalRect 0 0 n n) := by
  constructor
  · rintro ⟨b,t,hb,ht,p⟩
    refine ⟨orientSite true false b,orientSite true false t,hb,ht,p.orient_of_mapsTo true false ?_⟩
    intro z hz
    refine ⟨?_,⟨hz.2.2,hz.2.1⟩⟩
    change ω (orientSite true false (orientSite true false z)) = true
    rw [orientSite_involutive]
    exact hz.1
  · rintro ⟨l,r,hl,hr,p⟩
    exact ⟨orientSite true false l,orientSite true false r,hl,hr,
      p.orient_of_mapsTo true false (fun _ hz => ⟨hz.1,⟨hz.2.2,hz.2.1⟩⟩)⟩

theorem critical_square_crossing_half {n : ℕ} (hn : 0 < n) :
    (siteLaw critical).real (horizontalRect 0 0 n n) = 1/2 := by
  let μ := siteLaw critical
  let A := horizontalRect 0 0 n n
  let B := flipTranspose ⁻¹' A
  have measurable_A : MeasurableSet A :=
    (local_horizontalRect 0 0 n n).measurableSet (axisRectangle_finite 0 0 n n)
  have covers : A ∪ B = univ := by
    ext ω
    simp only [mem_union,mem_univ,iff_true]
    exact (hex_square_crossing_dichotomy n hn ω).imp_right square_vertical_transpose.mp
  have disjoint : Disjoint A B := Set.disjoint_left.mpr (by
    rintro ω ⟨l,r,hl,hr,p⟩ hB
    obtain ⟨b,t,hb,ht,q⟩ := square_vertical_transpose.mpr hB
    obtain ⟨z,hz,hz'⟩ := perpendicular_walks_meet hn inter_subset_right inter_subset_right hl hr hb ht p q
    have h1 : ω z = true := hz.target_mem.1
    have h2 : (!ω z) = true := hz'.target_mem.1
    rw [h1] at h2
    exact Bool.false_ne_true h2)
  have H := measureReal_union (μ := μ) disjoint (flipTranspose_preserves.measurable measurable_A)
  rw [covers,measureReal_def,measure_univ,ENNReal.toReal_one,
    flipTranspose_preserves.measureReal_preimage measurable_A.nullMeasurableSet] at H
  change (siteLaw critical).real A = 1/2
  linarith

#print axioms critical_square_crossing_half

end
end KiwiLean.R398.Arm

