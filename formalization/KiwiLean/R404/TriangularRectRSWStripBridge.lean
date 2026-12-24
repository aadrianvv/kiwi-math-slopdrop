
import KiwiLean.R404.TriangularRectRSWStripTrials

/-! A literal vertical crossing starts within the small-box core and
ends strictly outside the outer (11t)-box. Its whole route stays in the
original independent strip support. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

def bridgeHeight (t : ℕ) (peak z : Site) : ℕ :=
  (peak.2 + 12*(t:ℤ) - z.2).toNat

theorem out_bridge_geometry {t : ℕ} {peak z : Site} (hclose : latticeDist peak z≤5*t) :
    7*t≤bridgeHeight t peak z ∧ bridgeHeight t peak z≤17*t ∧
      z.2 + (bridgeHeight t peak z:ℤ) = peak.2 + 12*(t:ℤ) := by
  have B : z∈boxAround peak (5*t) := hclose
  rw [boxAround_eq_prod] at B
  have a : peak.2 - ((5*t:ℕ):ℤ) ≤ z.2 := B.2.1
  have b : z.2 ≤ peak.2 + ((5*t:ℕ):ℤ) := B.2.2
  unfold bridgeHeight
  omega

theorem bridge_rectangle_subset {t : ℕ} (column : ℤ) {peak z : Site}
    (hcol : |peak.1-column|≤2*(t:ℤ)) (hclose : latticeDist peak z≤5*t) :
    axisRectangle z.1 z.2 (t/4) (bridgeHeight t peak z) ⊆ stripTrialDomain t column peak := by
  rw [stripTrialDomain_eq_box hcol]
  have B : z∈boxAround peak (5*t) := hclose
  rw [boxAround_eq_prod] at B
  obtain ⟨_,_,endY⟩ := out_bridge_geometry hclose
  intro x hx
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hx
  change z.1 ≤ x.1 at a
  change x.1 ≤ z.1+((t/4:ℕ):ℤ) at b
  change z.2 ≤ x.2 at c
  change x.2 ≤ z.2+(bridgeHeight t peak z:ℤ) at d
  rw [endY] at d
  have a₀ : peak.1 - ((5*t:ℕ):ℤ) ≤ z.1 := B.1.1
  have b₀ : z.1 ≤ peak.1 + ((5*t:ℕ):ℤ) := B.1.2
  have c₀ : peak.2 - ((5*t:ℕ):ℤ) ≤ z.2 := B.2.1
  rw [boxAround_eq_prod]
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem vertical_bridge_to_trial {t : ℕ} (ht : 0<t) (column : ℤ) {peak z : Site}
    (hcol : |peak.1-column|≤2*(t:ℤ)) (hclose : latticeDist peak z≤5*t) :
    verticalRect z.1 z.2 (t/4) (bridgeHeight t peak z) ⊆ readColors (stripTrialDomain t column peak) ⁻¹'
      bridgeWalkTrial (stripTrialDomain t column peak) peak z t := by
  rintro ω ⟨x,y,startY,endY,path⟩
  refine ⟨x,?_,y,?_,?_⟩
  · have B := path.1.2
    have low : z.1≤x.1 := B.1.1
    have hi : x.1≤z.1+((t/4:ℕ):ℤ) := B.1.2
    rw [boxAround_eq_prod]
    exact ⟨⟨by omega,hi⟩,⟨by omega,by omega⟩⟩
  · rw [boxAround_eq_prod]
    intro h
    have bound : y.2≤peak.2+((11*t:ℕ):ℤ) := h.2.2
    rw [(out_bridge_geometry hclose).2.2] at endY
    omega
  · rw [localOpenSites_read]
    exact path.mono (inter_subset_inter_right _ (bridge_rectangle_subset column hcol hclose))

theorem StripWindow.bridge_trial {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m)
    {t J : ℕ} (ht : 20≤t) (hJ : 100≤J) (range : 22*t≤J*m) (column : ℤ) (peak z : Site)
    (hcol : |peak.1-column|≤2*(t:ℤ)) (hclose : latticeDist peak z≤5*t) :
    q^(2*J+1) ≤ (colorsOnLaw (stripTrialDomain t column peak) p).real
      (bridgeWalkTrial (stripTrialDomain t column peak) peak z t) := by
  obtain ⟨h₀,h₁,_⟩ := out_bridge_geometry hclose
  have ht4 : 0<t/4 := by omega
  have hp : 0<bridgeHeight t peak z := by omega
  have ratio : bridgeHeight t peak z≤J*(t/4) :=
    (h₁.trans (by omega : 17*t≤100*(t/4))).trans (Nat.mul_le_mul_right _ hJ)
  have size : bridgeHeight t peak z≤J*m := h₁.trans ((by omega : 17*t≤22*t).trans range)
  exact (H.vertical hm z.1 z.2 hp ht4 ratio size).trans
    (measureReal_le_trial_of_preimage_subset (finite_stripTrialDomain t column peak)
      (vertical_bridge_to_trial (by omega) column hcol hclose))

theorem StripWindow.reservoirTests {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m)
    {t J : ℕ} (ht : 20≤t) (hJ : 100≤J) (range : 22*t≤J*m) (column : ℤ) (peak z : Site)
    (hcol : |peak.1-column|≤2*(t:ℤ)) (hclose : latticeDist peak z≤5*t) :
    let S := stripTrialDomain t column peak
    let a := q^(2*J+1)
    a^4 ≤ (colorsOnLaw S p).real (smallCircuitTrial S z t) ∧
    a^4 ≤ (colorsOnLaw S p).real (largeCircuitTrial S peak t) ∧
    a ≤ (colorsOnLaw S p).real (bridgeWalkTrial S peak z t) :=
  ⟨H.small_trial hm ht (by omega) ((by omega : 2*t≤22*t).trans range) column peak z hcol hclose,
    H.large_trial hm (by omega) (by omega) range column peak hcol,
    H.bridge_trial hm ht hJ range column peak z hcol hclose⟩

#print axioms vertical_bridge_to_trial
#print axioms StripWindow.bridge_trial
#print axioms StripWindow.reservoirTests

end
end KiwiLean.R404.Triangular.RectPivotal

