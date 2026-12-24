import KiwiLean.R404.Dec23StripCircuitCore
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.Dec23OrdinaryStripGeometry
noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory Real RectPivotal
open scoped ENNReal Classical
/-- The same square-side argument works down to radius four with a slightly
larger bounded aspect constant. -/
theorem StripWindow.open_circuit_small {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m) (c : Site)
    {t J : ℕ} (ht : 4≤t) (hJ : 100≤J) (room : 2*t≤J*m) :
    (q^(2*J+1))^4≤(siteLaw p).real (openSurroundingCircuit c t) := by
  let k := t/4
  have hk : 0<k := by dsimp [k];omega
  have hr : k<t := by dsimp [k];omega
  have ratio : 2*t≤J*k := (by dsimp [k];omega : 2*t≤100*k).trans (Nat.mul_le_mul_right _ hJ)
  have sub : squareSideTests t k ⊆ openSurroundingCircuit 0 t := by
    intro ω hw
    obtain ⟨C,hC,h⟩ := squareSideTests_surrounds hk hr hw
    exact ⟨⟨C,hC,fun x hx=>⟨(by dsimp [k];omega : t/2≤t-k).trans (h x hx).1,(h x hx).2.1⟩⟩,
      fun x hx=>(h x hx).2.2⟩
  exact ((H.squareSides hm hk hr ratio room).trans (measureReal_mono sub)).trans (move_openSurroundingCircuit p c t)

/-- Every closed shield of scale t≥20, including 20≤t<80, is supplied by
an actual closed annular circuit in the narrower radius t/4. -/
theorem StripWindow.narrowClosed {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m t J : ℕ}
    (H : StripWindow (unitInterval.symm p) q m) (hm : 1≤m) (c : Site)
    (ht : 20≤t) (hJ : 100≤J) (room : 2*(t/4)≤J*m) :
    (q^(2*J+1))^4≤(siteLaw p).real (closedCircuitRSWEvent c t) := by
  have H' := StripWindow.open_circuit_small H hm c (show 4≤t/4 by omega) hJ room
  rw [←measureReal_closedCircuit p] at H'
  exact H'.trans (measureReal_mono (narrow_closed_circuit_fits c t))


#print axioms StripWindow.narrowClosed
end KiwiLean.R404.Triangular
end
