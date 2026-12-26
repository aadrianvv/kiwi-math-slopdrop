import KiwiLean.R404.RingRoughBarFamily

/-! Common-length vertical probes persist under refinement
and separate bounded translations of both terminals. Strict
clearance provides enough room for the translations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

def pole (h : ℕ) (u : Site) : Rect := ⟨u.1,u.1,u.2-h,u.2+h⟩
def point (K j : ℕ) (z : Site) : Site := (tilt K j z.1,tilt K j z.2)

def Aligned (R h : ℕ) (T : Query) :=
  ∃ u v, T.P = pole h u ∧ T.Q = pole h v ∧ clear T.D u ((R+1)*h) ∧
    clear T.D v ((R+1)*h) ∧ (R+1)*h < latticeDist u v

variable {K j k r R h : ℕ} {u v : Site} {D : Rect}

theorem tilted {a b : ℤ} (sm : j < K) (k : ℕ) (le : a+r < b) :
    tilt K j a + ↑(r*K:ℕ) < tilt K k b := by
  have cmp := mul_gap le K
  rw [add_mul] at cmp
  unfold tilt
  rw [Nat.cast_mul]
  omega

theorem clear_tilt (p : clear D u r) (sj : j < K) (sk : k < K) :
    clear (send K j D) (point K k u) (r*K) :=
  ⟨tilted sj k p.1,tilted sk j p.2.1,tilted sj k p.2.2.1,tilted sk j p.2.2.2⟩

theorem far_tilt (p : r < latticeDist u v) (sj : j < K) (sk : k < K) :
    r*K < latticeDist (point K j u) (point K k v) := by
  have e : u.1+r < v.1 ∨ v.1+r < u.1 ∨ u.2+r < v.2 ∨ v.2+r < u.2 := by
    simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub] at p
    omega
  simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,point]
  rcases e with a|a|a|a
  · have := tilted sj k a
    omega
  · have := tilted sk j a
    omega
  · have := tilted sj k a
    omega
  have := tilted sk j a
  omega

theorem pole_send (K j h : ℕ) (u : Site) :
    send K j (pole h u) = pole (h*K) (point K j u) := by
  simp only [send,pole,point,tilt,Nat.cast_mul]
  congr 1 <;> ring

theorem pole_move (p : clear D u ((R+1)*h)) (K j : ℕ) :
    move D (pole h u) K j = send K j (pole h u) := by
  have le : h ≤ (R+1)*h := Nat.le_mul_of_pos_left h (Nat.succ_pos _)
  unfold clear at p
  simp [move,pole,change,send,tilt,show u.1 ≠ D.xhi by omega,
    show u.2-h ≠ D.yhi by omega,show u.2+h ≠ D.yhi by omega]

#print axioms far_tilt
#print axioms pole_move

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
