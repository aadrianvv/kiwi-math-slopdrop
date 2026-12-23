
import KiwiLean.R404.Dec23StripWindowCore
import KiwiLean.R404.TriangularAnnularTrialsHarris
import KiwiLean.R398.Dec23PlacedCircuitCore

/-! # Annular circuit lower bounds from finite strip windows

Actual rectangular crossings give a genuine surrounding lattice
cycle in the exact annulus used in the ordinary R404 sampler. No
critical-only probability theorem is used in gluing and shifting. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set MeasureTheory
open KiwiLean.R398.Arm
open scoped ENNReal Classical
noncomputable section

theorem StripWindow.squareSides {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m)
    {r k j : ℕ} (hk : 0<k) (hr : k<r) (ratio : 2*r≤j*k) (range : 2*r≤j*m) :
    (q^(2*j+1))^4 ≤ (siteLaw p).real (squareSideTests r k) := by
  let μ := siteLaw p
  let a : ℝ := q^(2*j+1)
  let r' : ℤ := r
  let k' : ℤ := k
  let B := horizontalRect (-r') (-r') (2*r) k
  let T := horizontalRect (-r') (r'-k') (2*r) k
  let L := verticalRect (-r') (-r') k (2*r)
  let R := verticalRect (r'-k') (-r') k (2*r)
  have fB := axisRectangle_finite (-r') (-r') (2*r) k
  have fT := axisRectangle_finite (-r') (r'-k') (2*r) k
  have fL := axisRectangle_finite (-r') (-r') k (2*r)
  have fR := axisRectangle_finite (r'-k') (-r') k (2*r)
  have bB := local_horizontalRect (-r') (-r') (2*r) k
  have bT := local_horizontalRect (-r') (r'-k') (2*r) k
  have bL := local_verticalRect (-r') (-r') k (2*r)
  have bR := local_verticalRect (r'-k') (-r') k (2*r)
  have uB := upper_horizontalRect (-r') (-r') (2*r) k
  have uT := upper_horizontalRect (-r') (r'-k') (2*r) k
  have uL := upper_verticalRect (-r') (-r') k (2*r)
  have uR := upper_verticalRect (r'-k') (-r') k (2*r)
  have hpB : a≤μ.real B := H.horizontal hm (-r') (-r') (by omega) hk ratio range
  have hpT : a≤μ.real T := H.horizontal hm (-r') (r'-k') (by omega) hk ratio range
  have hpL : a≤μ.real L := H.vertical hm (-r') (-r') (by omega) hk ratio range
  have hpR : a≤μ.real R := H.vertical hm (r'-k') (-r') (by omega) hk ratio range
  have a0 : 0≤a := pow_nonneg H.pos.le _
  have pLR : a^2≤μ.real (L∩R) := by
    rw [pow_two]
    exact (mul_le_mul hpL hpR a0 measureReal_nonneg).trans
      (rect_harris p fL fR uL uR bL bR)
  have pTLR : a^3≤μ.real (T∩(L∩R)) := by
    rw [show a^3=a*(a^2) by ring]
    exact (mul_le_mul hpT pLR (sq_nonneg a) measureReal_nonneg).trans
      (rect_harris p fT (fL.union fR) uT (uL.inter uR) bT (bL.inter bR))
  change a^4 ≤ _
  rw [show a^4=a*(a^3) by ring]
  exact (mul_le_mul hpB pTLR (pow_nonneg a0 _) measureReal_nonneg).trans
    (rect_harris p fB (fT.union (fL.union fR)) uB (uT.inter (uL.inter uR)) bB (bT.inter (bL.inter bR)))

theorem move_openSurroundingCircuit (p : Set.Icc (0:ℝ) 1) (c : Site) (t : ℕ) :
    (siteLaw p).real (openSurroundingCircuit 0 t) ≤ (siteLaw p).real (openSurroundingCircuit c t) := by
  have sub : shiftConfig c ⁻¹' openSurroundingCircuit 0 t ⊆ openSurroundingCircuit c t := by
    rintro ω ⟨C,hC⟩
    simpa only [add_zero] using (show ω∈openSurroundingCircuit (c+0) t from
      ⟨C.shift c,C.shift_isOpen c hC⟩)
  exact ((measurePreserving_shiftConfig p c).measureReal_preimage
    (measurableSet_openSurroundingCircuit 0 t).nullMeasurableSet).symm.le.trans (measureReal_mono sub)

theorem StripWindow.open_circuit {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m) (c : Site)
    {t j : ℕ} (ht : 20≤t) (hj : 20≤j) (range : 2*t≤j*m) :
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

#print axioms StripWindow.open_circuit

end
end KiwiLean.R404.Triangular.RectPivotal

