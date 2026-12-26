import KiwiLean.R404.RingRoughPaintRows

/-! A collar wider than the paint makes the two original shell
terminals remote from every exposed shoulder. The central painted
patch is empty in its own punctured domain. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {k l r h s t u L K : ℕ} {f : Fin k → Site} {i j : Fin k}
  {x y : Site}

theorem shore_far (a : Scales l r h s t) (b : Corridor.Clear f l r h u t L)
    (slack : s+1+K ≤ u) (idx : GateIndex l)
    (hx : x ∈ translated (f j) (firstBank r idx) ∪ translated (f j) (nextBank r s t idx))
    (hy : y ∈ shore (patch f s (Corridor.window s t (f j)) i))
    (le : latticeDist x y ≤ K) : False := by
  have rad : latticeDist (f j) x ≤ L ∨ latticeDist (f j) x = t := by
    unfold translated at hx
    rw [← image_union] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    rw [origin_dist_moved]
    exact (gate_bank_radius a idx hz).imp_left fun c => c.trans b.inner
  by_cases same : j = i
  · subst j
    obtain ⟨z,hz,_⟩ := hy
    exact hz.1.2 hz.2
  have near := (latticeDist_triangle (f i) y x).trans
    (Nat.add_le_add (shore_close hy) ((latticeDist_comm _ _).trans_le le))
  have low := b.away same
  have sm := b.small
  have top := b.outer j i
  have dn := latticeDist_triangle (f j) x (f i)
  have up := latticeDist_triangle (f j) (f i) x
  rw [latticeDist_comm x (f i)] at dn
  omega

theorem terminal_gap (a : Scales l r h s t) (b : Corridor.Clear f l r h u t L)
    (slack : s+1+K ≤ u) (big : 8 ≤ l) (wide : 4*r ≤ h)
    (fine : K < r) (idx : GateIndex l) (j : Fin k) (p q : Bank k) (ne : p ≠ q)
    (hx : x ∈ bank (patch f s (Corridor.window s t (f j)))
      (translated (f j) (firstBank r idx)) (translated (f j) (nextBank r s t idx)) p)
    (hy : y ∈ bank (patch f s (Corridor.window s t (f j)))
      (translated (f j) (firstBank r idx)) (translated (f j) (nextBank r s t idx)) q)
    (le : latticeDist x y ≤ K) : False := by
  have rev := (latticeDist_comm _ _).trans_le le
  have main {z w : Site} (hz : z ∈ translated (f j) (firstBank r idx))
      (hw : w ∈ translated (f j) (nextBank r s t idx)) (near : latticeDist z w ≤ K) : False := by
    obtain ⟨z,hz,rfl⟩ := hz
    obtain ⟨w,hw,rfl⟩ := hw
    rw [latticeDist_add_left] at near
    exact row_distinct a big wide fine idx hz hw near
  rcases p with ⟨_ | _⟩ | c <;> rcases q with ⟨_ | _⟩ | d
  · exact ne rfl
  · exact main hx hy le
  · exact shore_far a b slack idx (j:=j) (i:=d) (.inl hx) hy le
  · exact main hy hx rev
  · exact ne rfl
  · exact shore_far a b slack idx (j:=j) (i:=d) (.inr hx) hy le
  · exact shore_far a b slack idx (j:=j) (i:=c) (.inl hy) hx rev
  · exact shore_far a b slack idx (j:=j) (i:=c) (.inr hy) hx rev
  have z := b.apart (show c ≠ d by intro e; exact ne (by rw [e]))
  have xy := (latticeDist_triangle (f c) x y).trans
    (Nat.add_le_add (shore_close (i:=c) hx) le)
  have bd := (latticeDist_triangle (f c) y (f d)).trans
    (Nat.add_le_add xy ((latticeDist_comm _ _).trans_le (shore_close (i:=d) hy)))
  omega

#print axioms terminal_gap
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
