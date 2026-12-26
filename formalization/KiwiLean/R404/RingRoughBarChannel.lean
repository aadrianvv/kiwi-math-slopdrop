import KiwiLean.R404.RingRoughBarTall
import KiwiLean.R404.RingRoughBarExit

/-! A path escaping from the middle cell must hit one
of the two bordering vertical segments or contain a long
vertical crossing in the same color. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

variable {m n : ℕ}

def fault (l p : ℤ) (m n : ℕ) (b : Bool) :=
  (tint b ⁻¹' verticalRect l (p+n) n (2*m*n)) ∪
  (tint b ⁻¹' verticalRect l (p-↑(2*m*n:ℕ)) n (2*m*n))

theorem price (l p : ℤ) (np : 0 < n) (m : ℕ) (b : Bool) :
    mass (fault l p m n b) ≤ 2*(1/2:ℝ)^m := by
  rw [two_mul]
  exact (measureReal_union_le ..).trans (add_le_add (colored np _ _ _ _) (colored np _ _ _ _))

theorem channel {l p : ℤ} {b : Bool} {ω : Config} {U : Set Site} {x y : Site}
    (mp : 0 < m) (np : 0 < n) (w : Walk U x y) (same : U ⊆ {z | ω z = b})
    (lo : l < x.1) (hi : x.1 < l+n) (down : p ≤ x.2) (up : x.2 < p+n)
    (far : (2*m+1)*n < latticeDist x y) (ok : ω ∉ fault l p m n b) :
    ∃ z : Site, Walk U x z ∧ (z.1 = l ∨ z.1 = l+n) ∧
      p-↑(2*m*n:ℕ) ≤ z.2 ∧ z.2 ≤ p+n+↑(2*m*n:ℕ) := by
  let h := (2*m*n:ℕ)
  have hp : (0:ℤ) < h := by unfold h;positivity
  have off : ¬(l < y.1 ∧ y.1 < l+n ∧ p-(h:ℤ) < y.2 ∧ y.2 < p+n+h) := by
    rw [add_mul,one_mul,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub] at far
    unfold h
    omega
  obtain ⟨z,e,v⟩ := exit w lo hi (by omega : p-(h:ℤ) < x.2) (by omega : x.2 < p+n+h) off
  have good : Walk (openSites (tint b ω) ∩ {s | l ≤ s.1 ∧ s.1 ≤ l+n}) x z := by
    rw [color]
    apply v.mono
    exact fun _ a => ⟨same a.1,a.2.1,a.2.2.1⟩
  rcases e with i|i|i|i
  · exact ⟨z,v.mono inter_subset_left,Or.inl i,v.target_mem.2.2.2⟩
  · exact ⟨z,v.mono inter_subset_left,Or.inr i,v.target_mem.2.2.2⟩
  · obtain ⟨a,c,j,k,q⟩ := (walk_reverse good).crosses_row_slab
      (by omega : p-(h:ℤ) < p-h+h) i.le (by omega)
    refine (ok (Or.inr ⟨a,c,j,k,?_⟩)).elim
    apply q.mono
    exact fun _ s => ⟨s.1.1,s.1.2,s.2⟩
  obtain ⟨a,c,j,k,q⟩ := good.crosses_row_slab
    (by omega : p+n < p+n+(h:ℤ)) up.le i.ge
  refine (ok (Or.inl ⟨a,c,j,k,?_⟩)).elim
  apply q.mono
  exact fun _ s => ⟨s.1.1,s.1.2,s.2⟩

#print axioms channel

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
