import KiwiLean.R404.Dec24FisherGeometryWindows
import KiwiLean.R404.TriangularFixedCircuitEq15

/-! Native fixed-circuit input supply for the canonical record row.
The microscopic annular radius floor(t/4) is at least 5 even when
t=20, so we use the exact square-side proof down to radius 4. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory RectPivotal OrdinaryArms KiwiLean.R398.Arm
open scoped ENNReal Classical

theorem RectPivotal.StripWindow.open_circuit_small {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m) (c : Site)
    {t j : ℕ} (ht : 4≤t) (hj : 20≤j) (range : 2*t≤j*m) :
    (q^(2*j+1))^4 ≤ (siteLaw p).real (openSurroundingCircuit c t) := by
  let k := t/4
  have hk : 0<k := by dsimp [k];omega
  have hr : k<t := by dsimp [k];omega
  have ratio : 2*t≤j*k := (by dsimp [k];omega : 2*t≤20*k).trans (Nat.mul_le_mul_right k hj)
  have sub : squareSideTests t k ⊆ openSurroundingCircuit 0 t := by
    intro ω hw
    obtain ⟨C,hC,h⟩ := squareSideTests_surrounds hk hr hw
    exact ⟨⟨C,hC,fun x hx =>
      ⟨(by dsimp [k];omega : t/2≤t-k).trans (h x hx).1,(h x hx).2.1⟩⟩,
      fun x hx => (h x hx).2.2⟩
  exact ((H.squareSides hm hk hr ratio range).trans (measureReal_mono sub)).trans
    (move_openSurroundingCircuit p c t)

theorem fixedCircuitEq15Inputs_of_two_strips {l m J : ℕ} {p : Set.Icc (0:ℝ) 1} {q K b : ℝ}
    (H : StripWindow p q m) (dual : StripWindow (unitInterval.symm p) q m)
    (hm : 1≤m) (hJ : 100≤J) (hl : 20≤l) (range : 22*l≤J*m)
    (arm : ∀ L : ℕ, 0<L → L≤3*l → b*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
      (siteLaw p).real (fullPlaneArm 0 L) ≤ K*(L:ℝ)^(-armExponent))
    (C : AnnularCandidate 0 l) :
    let a := q^(2*J+1)
    FixedCircuitEq15Inputs C p K b (a^4) (a^4) (a^4) a := by
  have upper (L : ℕ) (hL : 0<L) (hLt : L≤3*l) :
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent) := by
    rw [←origin_fullPlaneArm_eq_radius hL]
    exact (arm L hL hLt).2
  have lower (L : ℕ) (hL : 0<L) (hLt : L≤3*l) :
      b*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} := by
    rw [←origin_fullPlaneArm_eq_radius hL]
    exact (arm L hL hLt).1
  have circuit (t : ℕ) (ht : 20≤t) (htl : t≤l) (z : Site) :
      (q^(2*J+1))^4 ≤ (siteLaw p).real (closedCircuitRSWEvent z t) := by
    rw [←quarter_circuit_eq,measureReal_closedCircuit]
    exact dual.open_circuit_small hm z (by omega) (by omega : 20≤J) (by omega)
  refine { toFixedCircuitOrdinary := ⟨?_,?_,?_,?_⟩, outer_shield := ?_, outer_upper := upper, outer_lower := ?_ }
  · intro L hL hLt; exact upper L hL (by omega)
  · intro L hL hLt; exact lower L hL (by omega)
  · intro t ht htl z; exact circuit t ht (by omega) z
  · intro t ht ht0 htlarge j
    let d := C.chosenReservoirStrip ht0 htlarge j
    exact H.reservoirTests hm ht hJ (by omega) (reservoirStripCenter j) d.peak d.center d.peakInColumn d.centerClose
  · intro z; exact circuit l hl le_rfl z
  · exact lower (3*l) (by omega) le_rfl

#print axioms RectPivotal.StripWindow.open_circuit_small
#print axioms fixedCircuitEq15Inputs_of_two_strips
end KiwiLean.R404.Triangular
end
