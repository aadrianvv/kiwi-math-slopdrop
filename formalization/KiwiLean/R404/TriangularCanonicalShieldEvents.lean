import KiwiLean.R404.TriangularLiteralShieldTests
import KiwiLean.R404.TriangularReservoirCylinderTests

/-! Literal cylinder events in the §8 shield. Open joins require the
annular circuits and the joining path in the same window. The closed
events are horizontal and vertical walks in the stated rectangles. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

private def windowColors (b : Bool) (R : Finset Site) (ω : Config) : Set Site :=
  {z | ω z = b ∧ z ∈ R}

private theorem windowColors_eqOn {b : Bool} {R : Finset Site} {ω ω' : Config}
    (h : EqOn ω ω' (↑R : Set Site)) :
    windowColors b R ω = windowColors b R ω' := by
  ext z
  exact ⟨fun ⟨hz,hR⟩ => ⟨(h hR).symm.trans hz,hR⟩,fun ⟨hz,hR⟩ => ⟨(h hR).trans hz,hR⟩⟩

private theorem windowColors_true_mono {R : Finset Site} {old new : Config}
    (h : colorBelow old new) :
    windowColors true R new ⊆ windowColors true R old :=
  fun z ⟨hc,hr⟩ => ⟨h z hc,hr⟩

private theorem windowColors_false_mono {R : Finset Site} {old new : Config}
    (h : colorBelow old new) :
    windowColors false R old ⊆ windowColors false R new := by
  rintro z ⟨hc,hr⟩
  refine ⟨?_,hr⟩
  cases hN : new z with
  | false => rfl
  | true => simpa only [hc,Bool.false_eq_true] using h z hN

private def annularPairTest (R : Finset Site) (z z' : Site) (l : ℕ) : SupportedColorTest where
  sites := R
  event := {ω | ∃ (C : AnnularCandidate z l) (D : AnnularCandidate z' l),
    C.boundary ⊆ windowColors true R ω ∧ D.boundary ⊆ windowColors true R ω ∧
      ∃ x ∈ C.boundary, ∃ y ∈ D.boundary, Walk (windowColors true R ω) x y}
  reads := by
    intro ω ω' h
    change (∃ (C : AnnularCandidate z l) (D : AnnularCandidate z' l),
      C.boundary ⊆ windowColors true R ω ∧ D.boundary ⊆ windowColors true R ω ∧
        ∃ x ∈ C.boundary, ∃ y ∈ D.boundary, Walk (windowColors true R ω) x y) = _
    rw [windowColors_eqOn h]
    rfl

private theorem annularPairTest_increasing (R : Finset Site) (z z' : Site) (l : ℕ) :
    IncreasingColors (annularPairTest R z z' l).event := by
  rintro old new ⟨C,D,hC,hD,x,hx,y,hy,hw⟩ he
  exact ⟨C,D,hC.trans (windowColors_true_mono he),hD.trans (windowColors_true_mono he),
    x,hx,y,hy,hw.mono (windowColors_true_mono he)⟩

private def rootAnnularJoinTest (R : Finset Site) (z : Site) (l : ℕ) : SupportedColorTest where
  sites := R
  event := {ω | ∃ C : AnnularCandidate z l, C.boundary ⊆ windowColors true R ω ∧
    ∃ x ∈ C.boundary, Walk (windowColors true R ω) 0 x}
  reads := by
    intro ω ω' h
    change (∃ C : AnnularCandidate z l, C.boundary ⊆ windowColors true R ω ∧
      ∃ x ∈ C.boundary, Walk (windowColors true R ω) 0 x) = _
    rw [windowColors_eqOn h]
    rfl

private theorem rootAnnularJoinTest_increasing (R : Finset Site) (z : Site) (l : ℕ) :
    IncreasingColors (rootAnnularJoinTest R z l).event := by
  rintro old new ⟨C,hC,x,hx,hw⟩ he
  exact ⟨C,hC.trans (windowColors_true_mono he),x,hx,hw.mono (windowColors_true_mono he)⟩

private def closedWalkTest (R : Finset Site) (A B : Set Site) : SupportedColorTest where
  sites := R
  event := {ω | ∃ x ∈ A, ∃ y ∈ B, Walk (windowColors false R ω) x y}
  reads := by
    intro ω ω' h
    change (∃ x ∈ A, ∃ y ∈ B, Walk (windowColors false R ω) x y) = _
    rw [windowColors_eqOn h]
    rfl

private theorem closedWalkTest_decreasing (R : Finset Site) (A B : Set Site) :
    DownwardColors (closedWalkTest R A B).event := by
  rintro old new ⟨x,hx,y,hy,hw⟩ he
  exact ⟨x,hx,y,hy,hw.mono (windowColors_false_mono he)⟩

private theorem finite_shieldWindow (l : ℕ) (a b c d : ℤ) :
    (shieldWindow l a b c d).Finite := by
  refine ((Set.finite_Icc (a := a*(l:ℤ)) (b := b*(l:ℤ))).prod
    (Set.finite_Icc (a := c*(l:ℤ)) (b := d*(l:ℤ)))).subset ?_
  rintro x ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩

private theorem finite_shieldOpenWindow (l : ℕ) (i : ShieldOpenIndex) :
    (shieldOpenWindow l i).Finite := by
  unfold shieldOpenWindow
  split_ifs <;> exact finite_shieldWindow .. 

private theorem finite_shieldClosedWindow (k l : ℕ) (i : ShieldClosedIndex) :
    (shieldClosedWindow k l i).Finite := by
  unfold shieldClosedWindow
  split_ifs <;> exact finite_shieldWindow ..

def shieldCenter (l : ℕ) (i : ℤ) : Site := (8*i*(l:ℤ),0)

private theorem component_bounds_in_box {w : Site} {l : ℕ} {u : ℤ}
    (hw : w ∈ boxAround (u*(l:ℤ),0) l) :
    |w.1-u*(l:ℤ)| ≤ (l:ℤ) ∧ |w.2| ≤ (l:ℤ) := by
  have H : max (w.1-u*(l:ℤ)).natAbs w.2.natAbs ≤ l := by
    have H' : max (w.1-u*(l:ℤ)).natAbs (w.2-0).natAbs ≤ l := hw
    simpa only [sub_zero] using H'
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact ⟨by exact_mod_cast (le_max_left ..).trans H,by exact_mod_cast (le_max_right ..).trans H⟩

private theorem box_subset_window {l : ℕ} {u a b c d : ℤ}
    (ha : a ≤ u-1) (hb : u+1 ≤ b) (hc : c ≤ -1) (hd : 1 ≤ d) :
    boxAround (u*(l:ℤ),0) l ⊆ shieldWindow l a b c d := by
  intro z hz
  have H := component_bounds_in_box hz
  obtain ⟨h₁,h₂⟩ := abs_le.mp H.1
  obtain ⟨h₃,h₄⟩ := abs_le.mp H.2
  have hl : 0 ≤ (l:ℤ) := by positivity
  have hA := mul_le_mul_of_nonneg_right ha hl
  have hB := mul_le_mul_of_nonneg_right hb hl
  have hC := mul_le_mul_of_nonneg_right hc hl
  have hD := mul_le_mul_of_nonneg_right hd hl
  exact ⟨by nlinarith only [h₁,hA],by nlinarith only [h₂,hB],
    by nlinarith only [h₃,hC],by nlinarith only [h₄,hD]⟩

theorem shieldOpenWindow_contains_circuit_box (l : ℕ) (i : ShieldOpenIndex) :
    boxAround (shieldCenter l i.2) l ⊆ shieldOpenWindow l i := by
  unfold shieldOpenWindow
  split_ifs <;> exact box_subset_window (by omega) (by omega) (by omega) (by omega)

theorem shieldOpenWindow_contains_next_box (l : ℕ) (i : ShieldOpenIndex) (hi : i.1 ≠ 0) :
    boxAround (shieldCenter l (i.2+1)) l ⊆ shieldOpenWindow l i := by
  rw [shieldOpenWindow,ite_eq_right hi]
  exact box_subset_window (by omega) (by omega) (by omega) (by omega)

theorem shieldRootWindow_contains_first_box (l : ℕ) :
    boxAround (shieldCenter l 1) l ⊆ shieldRootWindow l :=
  box_subset_window (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def literalShieldRootTest (l : ℕ) : SupportedColorTest :=
  rootAnnularJoinTest (finite_shieldWindow l (-2) 10 (-2) 2).toFinset (shieldCenter l 1) l

def literalShieldOpenTest (l : ℕ) (i : ShieldOpenIndex) : SupportedColorTest :=
  if i.1 = 0 then SupportedColorTest.annularOpenTest (shieldCenter l i.2) l
  else annularPairTest (finite_shieldOpenWindow l i).toFinset (shieldCenter l i.2) (shieldCenter l (i.2+1)) l

def shieldClosedStart (k l : ℕ) (i : ShieldClosedIndex) : Set Site :=
  if i.1.val < 2 then {x | x.1 = (shieldClosedCenter k i-shieldClosedHalfWidth i)*(l:ℤ)}
  else if i.1 = 2 then {x | x.2 = 4*(l:ℤ)} else {x | x.2 = -6*(l:ℤ)}

def shieldClosedEnd (k l : ℕ) (i : ShieldClosedIndex) : Set Site :=
  if i.1.val < 2 then {x | x.1 = (shieldClosedCenter k i+shieldClosedHalfWidth i)*(l:ℤ)}
  else if i.1 = 3 then {x | x.2 = -4*(l:ℤ)} else {x | x.2 = 6*(l:ℤ)}

def literalShieldClosedTest (k l : ℕ) (i : ShieldClosedIndex) : SupportedColorTest :=
  closedWalkTest (finite_shieldClosedWindow k l i).toFinset (shieldClosedStart k l i) (shieldClosedEnd k l i)

/-- The literal §8 conjunction, ready for ordinary rectangle, annular
circuit and zero-join probability estimates. -/
def canonicalLiteralShieldTests (k l : ℕ) : LiteralShieldTests k l where
  root := literalShieldRootTest l
  opened := literalShieldOpenTest l
  closed := literalShieldClosedTest k l
  increasingRoot := rootAnnularJoinTest_increasing ..
  increasingOpen i := by
    unfold literalShieldOpenTest
    split_ifs
    · exact SupportedColorTest.annularOpenTest_increasing ..
    · exact annularPairTest_increasing ..
  decreasingClosed _ := closedWalkTest_decreasing ..
  rootSupport := fun _ hz => (finite_shieldWindow l (-2) 10 (-2) 2).mem_toFinset.mp hz
  openSupport i _ := by
    intro z hz
    unfold literalShieldOpenTest at hz
    split_ifs at hz
    · exact shieldOpenWindow_contains_circuit_box l i
        ((finite_boxAround (shieldCenter l i.2) l).mem_toFinset.mp hz)
    · exact (finite_shieldOpenWindow l i).mem_toFinset.mp hz
  closedSupport i _ := fun _ hz => (finite_shieldClosedWindow k l i).mem_toFinset.mp hz

theorem literalShieldRootTest_implies_zeroArm (l : ℕ) :
    (literalShieldRootTest l).event ⊆ fullPlaneArm 0 (l/1000) := by
  rintro ω ⟨C,_,w,hw,hWalk⟩
  have hBox : w ∈ boxAround (shieldCenter l 1) l := C.boundary_subset_box hw
  have hC := component_bounds_in_box hBox
  have H₁ := (abs_le.mp hC.1).1
  have hL : 0 ≤ (l:ℤ) := by positivity
  have hA : (l:ℤ) ≤ |w.1| := by
    refine le_trans ?_ (le_abs_self _)
    change -(l:ℤ) ≤ w.1-(8*(1:ℤ))*(l:ℤ) at H₁
    linarith only [H₁,hL]
  have hN : l ≤ w.1.natAbs := by
    rw [← Int.natCast_natAbs] at hA
    exact_mod_cast hA
  have hDist : w.1.natAbs ≤ latticeDist 0 w := by
    simp only [latticeDist,sub_zero]
    exact le_max_left ..
  exact ⟨w,(Nat.div_le_self _ _).trans (hN.trans hDist),hWalk.mono (fun _ hx => hx.1)⟩

theorem literalShield_implies_zeroArm {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (((canonicalLiteralShieldTests k l).skeleton hk hl).skeleton
      (shieldOpenIndices k) (shieldClosedIndices k)).event ⊆ fullPlaneArm 0 (l/1000) :=
  fun _ h => literalShieldRootTest_implies_zeroArm l h.1.1

#print axioms canonicalLiteralShieldTests
#print axioms literalShield_implies_zeroArm

end KiwiLean.R404.Triangular

