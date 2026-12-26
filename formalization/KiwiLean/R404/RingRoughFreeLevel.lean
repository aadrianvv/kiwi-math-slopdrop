import KiwiLean.R404.RingRoughMeanResult

/-! Move each port by a bounded lattice displacement at a
common large dilation. A positive integer label is recoverable from
every moved level, independently of the sign of the displacement. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

variable {K j k : ℕ} {u v w d : ℤ}

def TaggedLevel (K j : ℕ) (u : ℤ) := ∃ x : ℤ, |u-x*(K:ℤ)| = (j:ℤ)

def change (K j : ℕ) (d x : ℤ) :=
  if x = d then x*(K:ℤ)-j else x*(K:ℤ)+j

theorem change_tag (K j : ℕ) (d x : ℤ) : TaggedLevel K j (change K j d x) := by
  refine ⟨x,?_⟩
  unfold change
  rw [abs_eq (Int.natCast_nonneg j)]
  split <;> omega

theorem change_le (K j : ℕ) (d x : ℤ) :
    x*(K:ℤ)-j ≤ change K j d x ∧ change K j d x ≤ x*(K:ℤ)+j := by
  unfold change
  split <;> omega

theorem mul_gap (e : u < v) (K : ℕ) : u*(K:ℤ)+K ≤ v*(K:ℤ) := by
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right e (Int.natCast_nonneg K)

theorem TaggedLevel.unique (p : TaggedLevel K j u) (q : TaggedLevel K k u) (sm : j+k < K) :
    j = k := by
  obtain ⟨a,m⟩ := p
  obtain ⟨b,n⟩ := q
  rw [abs_eq (Int.natCast_nonneg j)] at m
  rw [abs_eq (Int.natCast_nonneg k)] at n
  rcases lt_trichotomy a b with lt|rfl|gt
  · have := mul_gap lt K
    omega
  · omega
  have := mul_gap gt K
  omega

theorem change_lt (sm : 2*j < K) (e : u < v) :
    change K j d u < change K j d v := by
  have := mul_gap e K
  have a := change_le K j d u
  have b := change_le K j d v
  omega

theorem change_in (sm : 2*j < K) (jp : 0 < j) (gap : u < v) (a : u ≤ w) (b : w ≤ v) :
    u*(K:ℤ) < change K j v w ∧ change K j v w < v*(K:ℤ) := by
  rcases b.eq_or_lt with rfl|e
  · have := mul_gap gap K
    rw [change,ite_eq_left rfl]
    omega
  have lo := mul_le_mul_of_nonneg_right a (Int.natCast_nonneg K)
  have := mul_gap e K
  rw [change,ite_eq_right e.ne]
  omega

#print axioms change_in

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
