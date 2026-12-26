import KiwiLean.R404.RingRoughMeanShift

/-! Uniform estimates for the comparison with the translated
larger domain. The constants are independent of n and t once the
integer pattern and desired error have been fixed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
variable {P Q D : Rect} {a e n m t : ℕ} {z : Site} {ε : ℝ}

theorem stretch_rate (P : Rect) : Limit (stretch P) ⟨P.xlo,P.xhi,P.ylo,P.yhi⟩ := by
  have sm : Slope (fun n => (n:ℤ)) 1 := by
    apply ((Slope.floor 1).add (-1)).congr'
    exact Eventually.of_forall fun n => by simp [meshRadius]
  have line (x : ℤ) : Slope (fun n => x*n) x := by simpa only [mul_one] using sm.mul x
  exact ⟨line _,line _,line _,line _⟩

theorem Segment.live (h : Segment P) : Live (stretch P) := by
  have mem : (P.xlo,P.ylo) ∈ P.sites := by
    simp only [Rect.sites,Set.mem_ofPred_eq]
    unfold Segment at h
    omega
  exact Eventually.of_forall fun n => ⟨_,stretch_mem mem n⟩

theorem measurable_trouble (d p q : Tile) (m n : ℕ) :
    MeasurableSet (trouble d p q m n) := by
  let r := cellsAt (meshRadius n) (1/(m:ℝ))
  let P : Tile := fun i => (p i).grow r
  let Q : Tile := fun i => (q i).grow r
  have eq : trouble d p q m n = ⋃ b : Bool, errors (openPath d P Q b n) (openPath d p q b n) := by
    ext ω
    simp only [trouble,Set.mem_ofPred_eq,mem_iUnion,errors,Set.mem_union,Set.mem_sdiff,
      openPath,P,Q,r]
    exact exists_congr fun _ => by tauto
  rw [eq]
  apply MeasurableSet.iUnion
  intro b
  have a := path_ms d P Q b n
  have u := path_ms d p q b n
  exact (a.diff u).union (u.diff a)

theorem afford {c : ℕ} (mp : 0 < m) (small : t*(c*m) ≤ n) :
    c*t ≤ cellsAt (meshRadius (n+a*t)) (1/(m:ℝ)) := by
  apply Nat.le_floor
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast mp : 0 < (m:ℝ))]
  unfold meshRadius
  push_cast
  have low : c*t*m ≤ n := by rwa [mul_comm c t,mul_assoc]
  exact_mod_cast low.trans (by omega : n ≤ n+a*t+1)

#print axioms afford
#print axioms measurable_trouble
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
