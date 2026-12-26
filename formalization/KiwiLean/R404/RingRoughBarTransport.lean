import KiwiLean.R404.RingRoughBarAligned

/-! The separated and distributed approximations retain
the common length across an entire panel. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

open Query
variable {R h j k K : ℕ} {T : Query}

theorem Aligned.adjust (a : Aligned R h T) (sm : 2*(j+k) < K) (jp : 0 < j) (kp : 0 < k) :
    Aligned R (h*K) (T.adjust sm jp kp) := by
  obtain ⟨u,v,p,q,b,c,f⟩ := a
  refine ⟨point K j u,point K k v,?_,?_,?_⟩
  · change move T.D T.P K j = _
    rw [p,pole_move b,pole_send]
  · change move T.D T.Q K k = _
    rw [q,pole_move c,pole_send]
  have eq : stretch T.D K = send K 0 T.D := by simp [stretch,send,tilt]
  have i : j < K := by omega
  have t : k < K := by omega
  have x := clear_tilt b (show 0 < K by omega) i
  have y := clear_tilt c (show 0 < K by omega) t
  rw [← eq] at x y
  rw [← mul_assoc]
  exact ⟨x,y,far_tilt f i t⟩

theorem Aligned.relocate (a : Aligned R h T) (kp : 0 < K) (sm : j < K) :
    Aligned R (h*K) (T.relocate kp j) := by
  obtain ⟨u,v,p,q,b,c,f⟩ := a
  refine ⟨point K j u,point K j v,?_,?_,?_⟩
  · change send K j T.P = _
    rw [p,pole_send]
  · change send K j T.Q = _
    rw [q,pole_send]
  rw [← mul_assoc]
  exact ⟨clear_tilt b sm sm,clear_tilt c sm sm,far_tilt f sm sm⟩

theorem from_suite {E : Signal} {m : ℕ} (mp : 0 < m) (mem : E ∈ suite (3*(R+1)) m) :
    ∃ T : Query, Aligned R (reach m) T ∧ T.vote = E := by
  obtain ⟨D,u,v,b,g,p,q,l,rfl⟩ := mem
  have le : (R+1)*reach m ≤ 3*(R+1)*m := by
    rw [mul_comm 3,mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold reach;omega)
  have cut {z} (a : clear D z (3*(R+1)*m)) : clear D z ((R+1)*reach m) := by
    unfold clear at *
    omega
  exact ⟨⟨_,_,_,b,g⟩,⟨u,v,rfl,rfl,cut p,cut q,le.trans_lt l⟩,rfl⟩

#print axioms from_suite

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
