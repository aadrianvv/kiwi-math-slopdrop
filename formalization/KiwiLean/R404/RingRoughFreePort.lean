import KiwiLean.R404.RingRoughFreeLevel

/-! The perturbed segment lies strictly inside the unchanged
scaled domain. Its four levels all carry the chosen label. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

variable {K j k : ℕ} {D P Q : Rect}

def levels (P : Rect) : Set ℤ := {P.xlo,P.xhi,P.ylo,P.yhi}

def interiorMark (P D : Rect) :=
  D.xlo < P.xlo ∧ P.xhi < D.xhi ∧ D.ylo < P.ylo ∧ P.yhi < D.yhi

theorem interiorMark.inside (a : interiorMark P D) : P.inside D :=
  ⟨a.1.le,a.2.1.le,a.2.2.1.le,a.2.2.2.le⟩

def move (D P : Rect) (K j : ℕ) : Rect :=
  ⟨change K j D.xhi P.xlo,change K j D.xhi P.xhi,
    change K j D.yhi P.ylo,change K j D.yhi P.yhi⟩

theorem move_levels (D P : Rect) (K j : ℕ) :
    ∀ x ∈ levels (move D P K j), TaggedLevel K j x := by
  intro x hx
  simp only [levels,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> exact change_tag ..

theorem wall_levels (D : Rect) (K : ℕ) :
    ∀ x ∈ levels (stretch D K), TaggedLevel K 0 x := by
  intro x hx
  simp only [levels,mem_insert_iff,mem_singleton_iff,stretch] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨D.xlo,by simp⟩
  · exact ⟨D.xhi,by simp⟩
  · exact ⟨D.ylo,by simp⟩
  exact ⟨D.yhi,by simp⟩

theorem Segment.active (s : Segment P) : Active P := by unfold Segment at s;unfold Active;omega

theorem move_segment (s : Segment P) (D : Rect) (sm : 2*j < K) : Segment (move D P K j) := by
  rcases s with ⟨e,h⟩|⟨e,h⟩
  · exact Or.inl ⟨congrArg (change K j _) e,change_lt sm h⟩
  exact Or.inr ⟨congrArg (change K j _) e,change_lt sm h⟩

theorem move_inside (s : Segment P) (sub : P.inside D) (size : Proper D)
    (sm : 2*j < K) (jp : 0 < j) : interiorMark (move D P K j) (stretch D K) :=
  ⟨(change_in sm jp size.1 sub.1 (s.active.1.trans sub.2.1)).1,
    (change_in sm jp size.1 (sub.1.trans s.active.1) sub.2.1).2,
    (change_in sm jp size.2 sub.2.2.1 (s.active.2.trans sub.2.2.2)).1,
    (change_in sm jp size.2 (sub.2.2.1.trans s.active.2) sub.2.2.2).2⟩

theorem Proper.stretch (h : Proper D) (kp : 0 < K) : Proper (Exact.stretch D K) :=
  ⟨mul_lt_mul_of_pos_right h.1 (by exact_mod_cast kp : (0:ℤ)<K),
    mul_lt_mul_of_pos_right h.2 (by exact_mod_cast kp : (0:ℤ)<K)⟩

theorem twice (P : Rect) (K n : ℕ) : stretch (stretch P K) n = stretch P (K*n) := by
  simp only [stretch,Nat.cast_mul,mul_assoc]

#print axioms move_inside

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
