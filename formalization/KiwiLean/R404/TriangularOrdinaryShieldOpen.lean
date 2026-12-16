import KiwiLean.R404.TriangularCanonicalShieldEvents

/-! R404 §8, ordinary crossing probabilities imply the open joining
requirements. A path between the inner cores must hit both prescribed
circuits; no independence between these three tests is assumed. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

private theorem finite_join_window (l : ℕ) (a b c d : ℤ) :
    (shieldWindow l a b c d).Finite := by
  refine ((Set.finite_Icc (a := a*(l:ℤ)) (b := b*(l:ℤ))).prod
    (Set.finite_Icc (a := c*(l:ℤ)) (b := d*(l:ℤ)))).subset ?_
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩

private theorem finite_open_join_box (l : ℕ) (i : ShieldOpenIndex) :
    (shieldOpenWindow l i).Finite := by
  unfold shieldOpenWindow
  split_ifs <;> exact finite_join_window ..

def literalShieldBridgeTest (l : ℕ) (i : ShieldOpenIndex) : SupportedColorTest :=
  SupportedColorTest.openWalkTest (finite_open_join_box l i).toFinset
    (boxAround (shieldCenter l i.2) (l/4)) (boxAround (shieldCenter l (i.2+1)) (l/4))

private theorem adjacent_shield_centers_dist (l : ℕ) (i : ℤ) :
    latticeDist (shieldCenter l i) (shieldCenter l (i+1)) = 8*l := by
  change max (8*(i+1)*(l:ℤ)-8*i*(l:ℤ)).natAbs (0-0:ℤ).natAbs = _
  rw [show 8*(i+1)*(l:ℤ)-8*i*(l:ℤ) = 8*(l:ℤ) by ring]
  simp [Int.natAbs_mul]

theorem disjoint_shield_centers_boxes {l : ℕ} (hl : 0 < l) (i : ℤ) :
    Disjoint (boxAround (shieldCenter l i) l) (boxAround (shieldCenter l (i+1)) l) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  have H := latticeDist_triangle (shieldCenter l i) z (shieldCenter l (i+1))
  have h₁ : latticeDist (shieldCenter l i) z ≤ l := hx
  have h₂ : latticeDist z (shieldCenter l (i+1)) ≤ l := by
    rw [latticeDist_comm]
    exact hy
  rw [adjacent_shield_centers_dist] at H
  omega

theorem hit_annular_boundary {U : Set Site} {z x y : Site} {l : ℕ}
    (C : AnnularCandidate z l) (h : Walk U x y) (hx : x ∈ C.inside) (hy : y ∉ C.inside) :
    ∃ c ∈ C.boundary, Walk U x c := by
  rcases h.stay_or_first_exit hx with hstay | ⟨u,v,hu,huv,hvU,hv⟩
  · exact (hy (Walk.target_mem hstay).2).elim
  · exact ⟨v,C.val.adjacent_leave_inside (Walk.target_mem hu).2 huv hv,
      (hu.mono Set.inter_subset_left).tail huv hvU⟩

/-- Two open circuits and a single ordinary core-to-core crossing
imply the exact existential joining event in §8. -/
theorem literalShieldBridge_and_circuits_subset_openTest {l : ℕ} (hl : 20 ≤ l)
    (i : ShieldOpenIndex) (hi : i.1 ≠ 0) :
    ((SupportedColorTest.annularOpenTest (shieldCenter l i.2) l).event ∩
      (SupportedColorTest.annularOpenTest (shieldCenter l (i.2+1)) l).event) ∩
        (literalShieldBridgeTest l i).event ⊆ (literalShieldOpenTest l i).event := by
  rintro ω ⟨⟨⟨C,hC⟩,⟨D,hD⟩⟩,⟨x,hx,y,hy,hw⟩⟩
  have hDis := Set.disjoint_left.mp (disjoint_shield_centers_boxes (l := l) (by omega) i.2)
  have xBox : x ∈ boxAround (shieldCenter l i.2) l := le_trans hx (Nat.div_le_self _ _)
  have yBox : y ∈ boxAround (shieldCenter l (i.2+1)) l := le_trans hy (Nat.div_le_self _ _)
  have yOut : y ∉ C.inside := fun hy' => hDis (C.inside_subset_box hy') yBox
  have xOut : x ∉ D.inside := fun hx' => hDis xBox (D.inside_subset_box hx')
  obtain ⟨a,ha,hA⟩ := hit_annular_boundary C hw (C.inner_box_inside hl hx) yOut
  obtain ⟨b,hb,hB⟩ := hit_annular_boundary D hw.symm (D.inner_box_inside hl hy) xOut
  rw [literalShieldOpenTest,ite_eq_right hi]
  refine ⟨C,D,?_,?_,a,ha,b,hb,(hA.symm.trans hw).trans hB⟩
  · intro w hw'
    exact ⟨hC hw',(finite_open_join_box l i).mem_toFinset.mpr
      (shieldOpenWindow_contains_circuit_box l i (C.boundary_subset_box hw'))⟩
  · intro w hw'
    exact ⟨hD hw',(finite_open_join_box l i).mem_toFinset.mpr
      (shieldOpenWindow_contains_next_box l i hi (D.boundary_subset_box hw'))⟩

/-- An ordinary uniform probability q for annular circuits and for
the bridge crossings supplies q³ for every literal open requirement.
Use Harris for the three simultaneously required increasing events. -/
theorem literalShieldOpenTest_lower_of_ordinary_crossings
    (p : Set.Icc (0:ℝ) 1) {l : ℕ} (hl : 20 ≤ l) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hCirc : ∀ j : ℤ, q ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest (shieldCenter l j) l).event)
    (hBridge : ∀ (i : ShieldOpenIndex), i.1 ≠ 0 → q ≤ (siteLaw p).real (literalShieldBridgeTest l i).event)
    (i : ShieldOpenIndex) : q^3 ≤ (siteLaw p).real (literalShieldOpenTest l i).event := by
  by_cases hi : i.1 = 0
  · rw [literalShieldOpenTest,ite_eq_left hi]
    have H : q^3 ≤ q := by
      nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq'),mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq')]
    exact H.trans (hCirc i.2)
  let A := SupportedColorTest.annularOpenTest (shieldCenter l i.2) l
  let B := SupportedColorTest.annularOpenTest (shieldCenter l (i.2+1)) l
  let C := literalShieldBridgeTest l i
  have ha := SupportedColorTest.annularOpenTest_increasing (shieldCenter l i.2) l
  have hb := SupportedColorTest.annularOpenTest_increasing (shieldCenter l (i.2+1)) l
  have hc : IncreasingColors C.event := SupportedColorTest.openWalkTest_increasing ..
  have hab : q*q ≤ (siteLaw p).real (A.inter B).event := by
    exact (mul_le_mul (hCirc i.2) (hCirc (i.2+1)) hq measureReal_nonneg).trans
      (siteLaw_harris_increasing p A.reads B.reads ha hb)
  calc
    q^3 = q*q*q := by ring
    _ ≤ (siteLaw p).real ((A.inter B).inter C).event :=
      (mul_le_mul hab (hBridge i hi) hq measureReal_nonneg).trans
        (siteLaw_harris_increasing p (A.inter B).reads C.reads (ha.inter hb) hc)
    _ ≤ _ := measureReal_mono (literalShieldBridge_and_circuits_subset_openTest hl i hi)
      (measure_ne_top _ _)

#print axioms literalShieldBridge_and_circuits_subset_openTest
#print axioms literalShieldOpenTest_lower_of_ordinary_crossings

end KiwiLean.R404.Triangular

