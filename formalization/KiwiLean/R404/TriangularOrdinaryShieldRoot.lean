import KiwiLean.R404.TriangularOrdinaryShieldOpen

/-! R404 §8, ordinary lower bound for the literal zero join: a
two-lattice-box arm, two circuits and one ordinary rectangle crossing
suffice, with each geometric witness kept inside the zero-join window. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

private theorem finite_literal_root_window (l : ℕ) : (shieldRootWindow l).Finite := by
  refine ((Set.finite_Icc (a := -2*(l:ℤ)) (b := 10*(l:ℤ))).prod
    (Set.finite_Icc (a := -2*(l:ℤ)) (b := 2*(l:ℤ)))).subset ?_
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩

def literalRootArmTest (l : ℕ) : SupportedColorTest :=
  SupportedColorTest.openWalkTest (finite_boxAround 0 (2*l)).toFinset {0}
    {x | latticeDist 0 x = 2*l}

def literalRootBridgeTest (l : ℕ) : SupportedColorTest :=
  SupportedColorTest.openWalkTest (finite_literal_root_window l).toFinset
    (boxAround 0 (l/4)) (boxAround (shieldCenter l 1) (l/4))

theorem literalRootArmTest_event (l : ℕ) :
    (literalRootArmTest l).event = fullPlaneArm 0 (2*l) := by
  ext ω
  rw [fullPlaneArm_iff_localized]
  change (∃ x ∈ ({0} : Set Site), ∃ y, latticeDist 0 y = 2*l ∧
    Walk (openSites ω ∩ ↑(finite_boxAround 0 (2*l)).toFinset) x y) ↔ _
  rw [Set.Finite.coe_toFinset]
  simp only [Set.mem_singleton_iff,exists_eq_left]

private theorem zeroArmBox_subset_rootWindow (l : ℕ) : boxAround 0 (2*l) ⊆ shieldRootWindow l := by
  intro z hz
  have H : max z.1.natAbs z.2.natAbs ≤ 2*l := by simpa [boxAround,latticeDist,siteRadius] using hz
  have H₁ : |z.1| ≤ 2*(l:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast (le_max_left ..).trans H
  have H₂ : |z.2| ≤ 2*(l:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast (le_max_right ..).trans H
  obtain ⟨a,b⟩ := abs_le.mp H₁
  obtain ⟨c,d⟩ := abs_le.mp H₂
  have hl : 0 ≤ (l:ℤ) := by positivity
  exact ⟨by linarith only [a],by linarith only [b,hl],by linarith only [c],d⟩

/-- Root arm and the three ordinary open tests imply the exact
zero-to-first-circuit joining event. -/
theorem literalRoot_four_tests_subset_join {l : ℕ} (hl : 20 ≤ l) :
    ((literalRootArmTest l).event ∩
      ((SupportedColorTest.annularOpenTest 0 l).event ∩
        (SupportedColorTest.annularOpenTest (shieldCenter l 1) l).event)) ∩
      (literalRootBridgeTest l).event ⊆ (literalShieldRootTest l).event := by
  rintro ω ⟨⟨hArm,⟨⟨C,hC⟩,⟨D,hD⟩⟩⟩,⟨u,hu,v,hv,hBridge⟩⟩
  let U := openSites ω ∩ (↑(finite_literal_root_window l).toFinset : Set Site)
  rw [literalRootArmTest_event] at hArm
  obtain ⟨x,hx,hWalk⟩ := fullPlaneArm_iff_localized.mp hArm
  have hSub : openSites ω ∩ boxAround 0 (2*l) ⊆ U := by
    intro w hw
    exact ⟨hw.1,(finite_literal_root_window l).mem_toFinset.mpr (zeroArmBox_subset_rootWindow l hw.2)⟩
  have hWalkU : Walk U 0 x := hWalk.mono hSub
  have hcU : C.boundary ⊆ U := by
    intro w hw
    have hw' : latticeDist 0 w ≤ l := C.boundary_subset_box hw
    have H : w ∈ boxAround 0 (2*l) := hw'.trans (by omega)
    exact ⟨hC hw,(finite_literal_root_window l).mem_toFinset.mpr (zeroArmBox_subset_rootWindow l H)⟩
  have hdU : D.boundary ⊆ U := fun _ hz =>
    ⟨hD hz,(finite_literal_root_window l).mem_toFinset.mpr (shieldRootWindow_contains_first_box l
      (D.boundary_subset_box hz))⟩
  have hxOut : x ∉ C.inside := by
    intro H
    have H' : latticeDist 0 x ≤ l := C.inside_subset_box H
    omega
  have hzero : (0 : Site) ∈ C.inside := C.inner_box_inside hl (by
    change latticeDist 0 0 ≤ l/4
    simp [latticeDist_self])
  obtain ⟨a,ha,hA⟩ := hit_annular_boundary C hWalkU hzero hxOut
  have hDis : Disjoint (boxAround 0 l) (boxAround (shieldCenter l 1) l) := by
    have hZ : shieldCenter l 0 = (0:Site) := by
      change ((8:ℤ)*0*(l:ℤ), (0:ℤ)) = ((0:ℤ),(0:ℤ))
      simp
    simpa only [hZ,zero_add] using disjoint_shield_centers_boxes (l := l) (by omega) 0
  have huBox : u ∈ boxAround 0 l := le_trans hu (Nat.div_le_self _ _)
  have hvBox : v ∈ boxAround (shieldCenter l 1) l := le_trans hv (Nat.div_le_self _ _)
  have huOut : u ∉ D.inside := fun hh => Set.disjoint_left.mp hDis huBox (D.inside_subset_box hh)
  have hvOut : v ∉ C.inside := fun hh => Set.disjoint_left.mp hDis (C.inside_subset_box hh) hvBox
  have hBU : Walk U u v := hBridge
  obtain ⟨b,hb,hB⟩ := hit_annular_boundary C hBU (C.inner_box_inside hl hu) hvOut
  obtain ⟨c,hc,hC'⟩ := hit_annular_boundary D hBU.symm (D.inner_box_inside hl hv) huOut
  have hct : Walk U 0 c := ((hA.trans ((C.val.walk_vertices ha hb).mono hcU)).trans
    (hB.symm.trans hBU)).trans hC'
  exact ⟨D,hdU,c,hc,hct⟩

/-- Harris pays the ordinary cost of the root join, with the single
arm probability supplying all of the factor l^(-a). -/
theorem literalShieldRootTest_lower_of_ordinary_tests
    (p : Set.Icc (0:ℝ) 1) {l : ℕ} (hl : 20 ≤ l) {q a : ℝ} (hq : 0 ≤ q) (_ha : 0 ≤ a)
    (hArm : a*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 (2*l)))
    (hC₀ : q ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest 0 l).event)
    (hC₁ : q ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest (shieldCenter l 1) l).event)
    (hBridge : q ≤ (siteLaw p).real (literalRootBridgeTest l).event) :
    (a*q^3)*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real (literalShieldRootTest l).event := by
  let A := literalRootArmTest l
  let B := SupportedColorTest.annularOpenTest 0 l
  let C := SupportedColorTest.annularOpenTest (shieldCenter l 1) l
  let D := literalRootBridgeTest l
  have aInc : IncreasingColors A.event := SupportedColorTest.openWalkTest_increasing ..
  have bInc : IncreasingColors B.event := SupportedColorTest.annularOpenTest_increasing ..
  have cInc : IncreasingColors C.event := SupportedColorTest.annularOpenTest_increasing ..
  have dInc : IncreasingColors D.event := SupportedColorTest.openWalkTest_increasing ..
  have hA : a*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real A.event := by
    simpa only [A,literalRootArmTest_event] using hArm
  have hBC : q*q ≤ (siteLaw p).real (B.inter C).event :=
    (mul_le_mul hC₀ hC₁ hq measureReal_nonneg).trans
      (siteLaw_harris_increasing p B.reads C.reads bInc cInc)
  have hABC : a*(l:ℝ)^(-armExponent)*(q*q) ≤ (siteLaw p).real (A.inter (B.inter C)).event :=
    (mul_le_mul hA hBC (by positivity) measureReal_nonneg).trans
      (siteLaw_harris_increasing p A.reads (B.inter C).reads aInc (bInc.inter cInc))
  calc
    _ = a*(l:ℝ)^(-armExponent)*(q*q)*q := by ring
    _ ≤ (siteLaw p).real ((A.inter (B.inter C)).inter D).event :=
      (mul_le_mul hABC hBridge hq measureReal_nonneg).trans
        (siteLaw_harris_increasing p (A.inter (B.inter C)).reads D.reads (aInc.inter (bInc.inter cInc)) dInc)
    _ ≤ _ := measureReal_mono (literalRoot_four_tests_subset_join hl) (measure_ne_top _ _)

#print axioms literalRoot_four_tests_subset_join
#print axioms literalShieldRootTest_lower_of_ordinary_tests

end KiwiLean.R404.Triangular

