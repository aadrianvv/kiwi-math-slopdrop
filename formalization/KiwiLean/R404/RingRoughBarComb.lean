import KiwiLean.R404.RingRoughBarGeometry
import KiwiLean.R404.RingRoughBarCatch

/-! The finite disjunction of connections between probe pairs
recovers a connection between the two original terminals. Only
two channel errors and one common port error enter the estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

variable {D P Q : Rect} {K n m r : ℕ}

def join (D P Q : Rect) (K m : ℕ) (b : Bool) : Signal :=
  fun n => {ω | ∃ u ∈ centers (stretch P K), ∃ v ∈ centers (stretch Q K),
    ω ∈ link (stretch D K) (rod m u) (rod m v) b n}

def comb (T : Query) (K m : ℕ) := signed (join T.D T.P T.Q K m T.color) T.color

theorem lost (h : Geometry D P Q) (b : Bool) (sm : reach m < K) (mp : 0 < m)
    (np : 0 < n) :
    link D P Q b (K*n) \ join D P Q K m b n ⊆
      bad (stretch P K) m n b ∪ bad (stretch Q K) m n b := by
  rintro ω ⟨⟨x,hx,y,hy,w⟩,no⟩
  by_contra miss
  rw [Set.mem_union,not_or] at miss
  change x ∈ (stretch P (K*n)).sites at hx
  change y ∈ (stretch Q (K*n)).sites at hy
  have far := (Nat.mul_lt_mul_of_pos_right sm np).trans_le
    (stretch_gap h.off (Nat.mul_pos (by omega) np) hx hy)
  rw [← twice] at hx hy
  obtain ⟨u,i,a,c,e⟩ := intercept mp np w inter_subset_right hx far miss.1
  obtain ⟨v,j,d,f,g⟩ := intercept mp np (walk_reverse w) inter_subset_right hy
    (by rwa [latticeDist_comm]) miss.2
  apply no
  refine ⟨u,i,v,j,a,c,d,f,?_⟩
  rw [twice]
  exact ((walk_reverse e).trans w).trans g

theorem gained (D P Q : Rect) (b : Bool) (sm : reach m*n ≤ r) :
    join D P Q K m b n \ link D P Q b (K*n) ⊆
      loss (stretch D (K*n)) (stretch P (K*n)) (stretch Q (K*n)) r := by
  rintro ω ⟨⟨u,i,v,j,p⟩,no⟩
  unfold link openPath at p
  rw [twice] at p
  exact loss_sub (within i sm) (within j sm) _ b ⟨p,no⟩

theorem discrepancy (T : Query) (small : reach m < K) (mp : 0 < m) (np : 0 < n)
    (sm : reach m*n ≤ r) :
    errors (T.vote (K*n)) (comb T K m n) ⊆
      (bad (stretch T.P K) m n T.color ∪ bad (stretch T.Q K) m n T.color) ∪
      loss (stretch T.D (K*n)) (stretch T.P (K*n)) (stretch T.Q (K*n)) r := by
  have c := union_subset_union (lost T.geometry T.color small mp np)
    (gained (K:=K) T.D T.P T.Q T.color sm)
  unfold Query.vote event comb signed
  split
  · exact c
  apply subset_trans _ c
  unfold link errors
  tauto_set

#print axioms discrepancy

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
