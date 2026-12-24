
import KiwiLean.R404.TriangularReservoirGridRSWGeometry
import KiwiLean.R404.TriangularRectRSWCircuits

/-! A single literal strip window supplies every finite test of the
many-box grid. The start and link support sets are constructed
rectangles and the latter lie entirely in the translated interior. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

structure GridOrdinary (p : Set.Icc (0:ℝ) 1) (z : Site) (m t l : ℕ)
    (D : Set Site) (cCross : ℝ) : Prop where
  circuit : ∀ a : ReservoirGridIndex m,
    cCross ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest (translatedReservoirArrayCenter z t a) t).event
  bridgeInside : ∀ e : ReservoirGridEdge m, (gridBridgeSites z t e : Set Site) ⊆ D
  start : cCross ≤ (siteLaw p).real (SupportedColorTest.openWalkTest (gridStartSites m z t l)
    (boxAround (gridStartCenter m z t) (t/4)) Dᶜ).event
  link : ∀ e : ReservoirGridEdge m,
    cCross ≤ (siteLaw p).real (SupportedColorTest.openWalkTest (gridBridgeSites z t e)
      (boxAround (translatedReservoirArrayCenter z t e.val.1) (t/4))
      (boxAround (translatedReservoirArrayCenter z t e.val.2) (t/4))).event

theorem StripWindow.grid_link {p : Set.Icc (0:ℝ) 1} {q : ℝ} {M : ℕ}
    (W : StripWindow p q M) (hM : 1≤M) {m t J : ℕ} (ht : 20≤t)
    (ratio : 6*t≤J*(t/4)) (range : 6*t≤J*M)
    (z : Site) (e : ReservoirGridEdge m) :
    q^(2*J+1) ≤ (siteLaw p).real (SupportedColorTest.openWalkTest (gridBridgeSites z t e)
      (boxAround (translatedReservoirArrayCenter z t e.val.1) (t/4))
      (boxAround (translatedReservoirArrayCenter z t e.val.2) (t/4))).event := by
  let a := translatedReservoirArrayCenter z t e.val.1
  let b := translatedReservoirArrayCenter z t e.val.2
  have t4 : 0<t/4 := by omega
  rcases e.property with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have H : b.1=a.1+(6*t:ℕ) ∧ b.2=a.2 := translated_array_horizontal z h₁ h₂
    have hS : axisRectangle a.1 a.2 (6*t) (t/4) ⊆ (gridBridgeSites z t e : Set Site) := by
      intro x hx
      simpa only [coe_gridBridgeSites,gridBridgeRegion,ite_eq_left h₁,a] using hx
    exact (W.horizontal hM a.1 a.2 (by omega) t4 ratio range).trans
      (measureReal_mono (horizontal_gridLink_crossing_sub H.1 H.2 hS))
  · have no : e.val.2.1.val≠e.val.1.1.val+1 := by rw [h₁];omega
    have H : b.1=a.1 ∧ b.2=a.2+(6*t:ℕ) := translated_array_vertical z h₁ h₂
    have hS : axisRectangle a.1 a.2 (t/4) (6*t) ⊆ (gridBridgeSites z t e : Set Site) := by
      intro x hx
      simpa only [coe_gridBridgeSites,gridBridgeRegion,ite_eq_right no,a] using hx
    exact (W.vertical hM a.1 a.2 (by omega) t4 ratio range).trans
      (measureReal_mono (vertical_gridLink_crossing_sub H.1 H.2 hS))

theorem StripWindow.grid_start {p : Set.Icc (0:ℝ) 1} {q : ℝ} {M : ℕ}
    (W : StripWindow p q M) (hM : 1≤M) {m t l J : ℕ} (ht : 20≤t) (hl : 0<l)
    (ratio : 2*l≤J*(t/4)) (range : 2*l≤J*M) (z : Site)
    {D : Set Site} (hOut : D⊆boxAround z l) :
    q^(2*J+1) ≤ (siteLaw p).real (SupportedColorTest.openWalkTest (gridStartSites m z t l)
      (boxAround (gridStartCenter m z t) (t/4)) Dᶜ).event :=
  (W.horizontal hM (gridStartCenter m z t).1 (gridStartCenter m z t).2
    (by omega) (by omega) ratio range).trans (measureReal_mono (gridStart_crossing_sub z hl hOut))

theorem StripWindow.gridOrdinary {p : Set.Icc (0:ℝ) 1} {q : ℝ} {M : ℕ}
    (W : StripWindow p q M) (hM : 1≤M) {m t l J : ℕ} (ht : 20≤t) (hJ : 20≤J)
    (hScale : 100*(m+1)*t≤l) (ratio : 2*l≤J*(t/4)) (range : 2*l≤J*M) (z : Site)
    {D : Set Site} (hIn : boxAround z (l/10)⊆D) (hOut : D⊆boxAround z l) :
    let a := q^(2*J+1)
    GridOrdinary p z m t l D (min a (a^4)) := by
  let a := q^(2*J+1)
  have small : 100*t≤l := (Nat.mul_le_mul_right t (by omega : 100≤100*(m+1))).trans hScale
  have wsmall : 6*t≤2*l := by omega
  have hl : 0<l := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    exact (min_le_right a (a^4)).trans (W.open_circuit hM _ ht hJ ((by omega : 2*t≤2*l).trans range))
  · intro e
    rw [coe_gridBridgeSites]
    exact (gridBridgeRegion_central z hScale e).trans hIn
  · exact (min_le_left a (a^4)).trans (W.grid_start hM ht hl ratio range z hOut)
  · intro e
    exact (min_le_left a (a^4)).trans (W.grid_link hM ht (wsmall.trans ratio) (wsmall.trans range) z e)

#print axioms StripWindow.grid_start
#print axioms StripWindow.grid_link
#print axioms StripWindow.gridOrdinary

end
end KiwiLean.R404.Triangular.RectPivotal

