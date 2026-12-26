import KiwiLean.R404.RingRoughFreeEquivalent

/-! The first exit from a rectangular cell is still
accessible by a walk confined to that closed cell. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

theorem exit {U : Set Site} {x y : Site} {l r b t : ℤ}
    (w : Walk U x y) (a : l < x.1) (c : x.1 < r) (d : b < x.2) (e : x.2 < t)
    (out : ¬(l < y.1 ∧ y.1 < r ∧ b < y.2 ∧ y.2 < t)) :
    ∃ z : Site, (z.1 = l ∨ z.1 = r ∨ z.2 = b ∨ z.2 = t) ∧
      Walk (U ∩ {v | l ≤ v.1 ∧ v.1 ≤ r ∧ b ≤ v.2 ∧ v.2 ≤ t}) x z := by
  let V := U ∩ {v | l ≤ v.1 ∧ v.1 ≤ r ∧ b ≤ v.2 ∧ v.2 ≤ t}
  let found := ∃ z : Site, (z.1 = l ∨ z.1 = r ∨ z.2 = b ∨ z.2 = t) ∧ Walk V x z
  suffices h : found ∨ (Walk V x y ∧ l < y.1 ∧ y.1 < r ∧ b < y.2 ∧ y.2 < t) from
    h.resolve_right fun m => out m.2
  obtain ⟨m,h⟩ := w
  clear out
  induction h with
  | refl => exact Or.inr ⟨Walk.refl ⟨m,a.le,c.le,d.le,e.le⟩,a,c,d,e⟩
  | @tail p q _ edge ih =>
    rcases ih with ok | ⟨h,i,j,k,f⟩
    · exact Or.inl ok
    have ub : l ≤ q.1 ∧ q.1 ≤ r ∧ b ≤ q.2 ∧ q.2 ≤ t := by
      have adj := edge.1
      simp only [adjacent,abs_eq (by norm_num : (0:ℤ) ≤ 1)] at adj
      omega
    have v := h.tail edge.1 (show q ∈ V from ⟨edge.2,ub⟩)
    by_cases hit : q.1 = l ∨ q.1 = r ∨ q.2 = b ∨ q.2 = t
    · exact Or.inl ⟨q,hit,v⟩
    exact Or.inr ⟨v,by omega⟩

#print axioms exit

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
