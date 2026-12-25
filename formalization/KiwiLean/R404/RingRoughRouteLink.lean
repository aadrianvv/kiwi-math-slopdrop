import KiwiLean.R404.RingRoughRouteTest

/-! Any spurious agreement at a second-row gate would join the two
true last contacts outside the original hole. Relays use the larger
annulus so the intermediate rim itself is always a bulk location. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock Corridor Seam.Arms Nolin Nolin.Gates RimRead
open scoped Classical

variable {l r h s : ℕ} {R : ℝ} {u : Config} {b : Bool}

theorem road_relay (scale : RoadScale l r h s R) (clear : good l r h u)
    {c x y a d : Site} (mem : c ∈ row l r ∪ row (2*l) r)
    (hx : x ∈ gate r c) (hy : y ∈ gate r c)
    (far : a ∉ boxAround c (h+1)) (out : d ∉ boxAround c (h+1))
    (p : Walk (diskColor R (l*r-1) u b) x a) (q : Walk (diskColor R (l*r-1) u b) y d) :
    Walk (diskColor R (s+1) u b) x y := by
  have sub : diskColor R (l*r-1) u b ⊆ openSites (matching u b) := by
    rw [match_sites]; exact fun _ h => h.2.2
  have path := join_gate scale.fine hx hy far out (p.mono sub) (q.mono sub) (clear c mem b)
  rw [match_sites] at path
  refine path.mono ?_
  intro z hz
  have cases : latticeDist 0 c = l*r ∨ latticeDist 0 c = 2*(l*r) :=
    (Finset.mem_union.mp mem).imp row_dist (fun e => (row_dist e).trans (mul_assoc ..))
  have dn := Corridor.lower hz.2
  have up := upper hz.2
  have low := scale.low
  exact ⟨scale.room (show latticeDist 0 z ≤ 2*(l*r)+h+3 by omega),
    not_le.mpr (show s+1 < latticeDist 0 z by omega),hz.1⟩

theorem road_sub (scale : RoadScale l r h s R) :
    diskColor R (l*r-1) u b ⊆ diskColor R (s+1) u b := by
  intro z hz
  have bound : s+1 ≤ l*r-1 := by have := scale.low; omega
  exact ⟨hz.1,fun h => hz.2.1 (show latticeDist 0 z ≤ l*r-1 from le_trans h bound),hz.2.2⟩

theorem road_join (scale : RoadScale l r h s R) (clear : good l r h u)
    {i j : Fin (8*l)} {k : Fin (8*(2*l))} {x y a d : Site}
    (hx : x ∈ sector r i) (hy : y ∈ sector r j)
    (far : R-1 ≤ euclideanRadius a) (out : R-1 ≤ euclideanRadius d)
    (p : Walk (diskColor R (l*r-1) u b) x a) (q : Walk (diskColor R (l*r-1) u b) y d)
    (one : road R r u b i (secondGate r k)) (two : road R r u b j (secondGate r k)) :
    Walk (diskColor R (s+1) u b) a d := by
  obtain ⟨v,hv,w,hw,P⟩ := one
  obtain ⟨v',hv',w',hw',Q⟩ := two
  have size := scale.gap
  have fine := scale.fine
  have lmem (e : Fin (8*l)) : rowPoint l r e ∈ row l r := row_mem.mpr ⟨_,rfl⟩
  have rmem : rowPoint (2*l) r k ∈ row (2*l) r := row_mem.mpr ⟨_,rfl⟩
  have big := (row_dist rmem).trans (mul_assoc ..)
  have last {z : Site} (remote : R-1 ≤ euclideanRadius z) (e : Fin (8*l)) :
      z ∉ boxAround (rowPoint l r e) (h+1) := by
    intro hit
    have := upper hit
    have := scale.far remote
    have := row_dist (lmem e)
    omega
  have outer {z : Site} (hit : z ∈ secondGate r k) (e : Fin (8*l)) :
      z ∉ boxAround (rowPoint l r e) (h+1) := by
    intro low
    have := upper low
    have := Corridor.lower hit
    have := row_dist (lmem e)
    omega
  have inner {z : Site} {e : Fin (8*l)} (hit : z ∈ sector r e) :
      z ∉ boxAround (rowPoint (2*l) r k) (h+1) := by
    intro high
    have := Corridor.lower high
    have := hit.1
    omega
  have ls : 2 ≤ l*r := by omega
  have left := road_relay scale clear (Finset.mem_union_left _ (lmem i))
    (sector_near ls hx) (sector_near ls hv) (last far i) (outer hw i) p P
  have mid := road_relay scale clear (Finset.mem_union_right _ rmem)
    hw hw' (inner hv) (inner hv') P.symm Q.symm
  have right := road_relay scale clear (Finset.mem_union_left _ (lmem j))
    (sector_near ls hy) (sector_near ls hv') (last out j) (outer hw' j) q Q
  have sub : diskColor R (l*r-1) u b ⊆ diskColor R (s+1) u b := road_sub scale
  exact (p.symm.mono sub).trans (left.trans ((P.mono sub).trans (mid.trans
    ((Q.symm.mono sub).trans (right.symm.trans (q.mono sub))))))

#print axioms road_join
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
