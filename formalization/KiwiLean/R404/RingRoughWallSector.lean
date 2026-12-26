import KiwiLean.R404.RingRoughWallGrid

/-! Every sector and gate in the two-row tests shares the same grid
of axial levels. Integer layers are allowed even at a corner or the
last admissible point of a half-open interval. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
open Nolin.Gates
variable {L : Lines} {r : ℕ → ℕ} {l : ℕ}

theorem Steps.line (s : Steps L r) (k : ℤ) {f : Level}
    (eq : ∀ n, f n = k*r n) : Tracks L f :=
  (s k).congr (Eventually.of_forall fun n => (eq n).symm)

theorem Steps.sector (s : Steps L r) (i : Fin (8*l)) : AlignedSet L (sectionAt r i) := by
  let R : Level := fun n => ↑(l*r n)
  let a : Level := fun n => (i.val:ℤ)*r n
  let b : Level := fun n => a n + r n
  have pos : Tracks L R := s.line l (by intro n; simp [R])
  have neg : Tracks L (fun n => -R n) := s.line (-l) (by intro n; simp [R])
  have low (j : ℤ) : Tracks L (fun n => a n-j*R n) :=
    s.line (i.val-j*l) (by intro n; dsimp only [a,R]; push_cast; ring)
  have high (j : ℤ) : Tracks L (fun n => b n-j*R n) :=
    s.line (i.val+1-j*l) (by intro n; dsimp only [b,a,R]; push_cast; ring)
  have low' (j : ℤ) : Tracks L (fun n => j*R n-a n) :=
    s.line (j*l-i.val) (by intro n; dsimp only [a,R]; push_cast; ring)
  have high' (j : ℤ) : Tracks L (fun n => j*R n-b n) :=
    s.line (j*l-(i.val+1)) (by intro n; dsimp only [b,a,R]; push_cast; ring)
  have l1 : Tracks L (fun n => a n-R n) := by simpa only [one_mul] using low 1
  have h1 : Tracks L (fun n => b n-R n) := by simpa only [one_mul] using high 1
  simp only [AlignedSet,sectionAt,sides,Finset.forall_mem_insert,Finset.mem_singleton,
    forall_eq]
  exact ⟨⟨neg.max l1,pos.min (h1.sub 1),neg,neg⟩,
    ⟨pos,pos,(neg.add 1).max (low 3),pos.min ((high 3).sub 1)⟩,
    ⟨neg.max ((high' 5).add 1),(pos.sub 1).min (low' 5),pos,pos⟩,
    ⟨neg,neg,(neg.add 1).max ((high' 7).add 1),(pos.sub 1).min (low' 7)⟩⟩

theorem rim_mul (u j : ℤ) (w : ℕ) :
    rimAt (u*w) (j*w) = ((rimAt u j).1*w,(rimAt u j).2*w) := by
  by_cases z : w = 0
  · simp [z,rimAt]
  have p : 0 < (w:ℤ) := by omega
  simp only [rimAt,← mul_assoc,mul_le_mul_iff_left₀ p]
  split_ifs <;> simp only [Prod.mk.injEq] <;> constructor <;> first | trivial | ring

theorem Steps.row (s : Steps L r) (i : Fin (8*l)) : AlignedSet L (Banks.row r i) := by
  let c := rimAt l i.val
  have eq (n) : rowPoint l (r n) i = (c.1*r n,c.2*r n) := by
    rw [rowPoint,rim_mul]
  simp only [AlignedSet,Banks.row,box,single,Finset.mem_singleton,forall_eq]
  constructor
  · apply s.line (c.1-2); intro n; simp only [Rect.box,eq,Nat.cast_mul,Nat.cast_ofNat];ring
  · apply s.line (c.1+2); intro n; simp only [Rect.box,eq,Nat.cast_mul,Nat.cast_ofNat];ring
  · apply s.line (c.2-2); intro n; simp only [Rect.box,eq,Nat.cast_mul,Nat.cast_ofNat];ring
  apply s.line (c.2+2); intro n; simp only [Rect.box,eq,Nat.cast_mul,Nat.cast_ofNat];ring

#print axioms Steps.sector
#print axioms Steps.row
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
