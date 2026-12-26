import KiwiLean.R404.RingRoughPaintProbe

/-! A domain cut by arbitrarily many rectangles retains large
opposite-face gaps to a fixed terminal, provided the reversed faces
of every deleted rectangle have such gaps. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {K M n : ℕ} {A B C : Banks} {d h : Tile}

def tips (u : Rect) : Rect := ⟨u.xhi+1,u.xlo-1,u.yhi+1,u.ylo-1⟩

def Broad (K M : ℕ) (u v : Rect) := Bands K M u v ∧ Bands K M v u

theorem broad_trim {u : Rect} (a : Broad K M (d n) u)
    (b : Broad K M (tips (h n)) u) :
    ∀ q ∈ Banks.trim d h, Broad K M (q n) u := by
  simp only [Broad,Bands,tips,Banks.trim,Finset.forall_mem_insert,Finset.mem_singleton,
    forall_eq] at *
  repeat' constructor
  all_goals omega

def WideWith (K M n : ℕ) (A B : Banks) :=
  ∀ d ∈ A, ∀ b ∈ B, Broad K M (d n) (b n)

def ClearOf (K M n : ℕ) (A B : Banks) :=
  ∀ d ∈ A, ∀ b ∈ B, Broad K M (tips (d n)) (b n)

theorem WideWith.avoid (a : WideWith K M n A B) {U : List Tile}
    (b : ∀ h ∈ U, ∀ t ∈ B, Broad K M (tips (h n)) (t n)) :
    WideWith K M n (Banks.avoid A U) B := by
  induction U generalizing A with
  | nil => exact a
  | cons h hs ih =>
    rw [List.forall_mem_cons] at b
    apply ih _ b.2
    intro q hq t ht
    obtain ⟨d,hd,mem⟩ := Finset.mem_biUnion.mp hq
    exact broad_trim (a d hd t ht) (b.1 t ht) q mem

theorem WideWith.remove (a : WideWith K M n A B) (b : ClearOf K M n C B) :
    WideWith K M n (Banks.remove A C) B :=
  a.avoid (by simpa only [ClearOf,Finset.mem_toList] using b)

theorem forward_gap {f g : Level} (a : Known f) (b : Known g) (ne : grade f ≠ grade g)
    (K M : ℕ) :
    ∀ᶠ n in atTop, f n+1 ≤ g n+2*K → f n+1+M ≤ g n := by
  rcases ne.lt_or_gt with lt|gt
  · filter_upwards [(a.grade_ok.add (1+M)).order b.grade_ok lt] with n ok _
    omega
  filter_upwards [(b.grade_ok.add (2*K+1)).order a.grade_ok gt] with n ok bad
  omega

#print axioms WideWith.remove
#print axioms forward_gap
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
