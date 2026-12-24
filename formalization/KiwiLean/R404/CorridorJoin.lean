import KiwiLean.R404.CorridorGrid

/-! # Joining through an intervening gate

The inner and outer rims are one test each. Every other test
connects gates on two different rows. Thus each witness leaving a
gate reaches a site far from it, even for a negative test in which
the two selected components must remain distinct. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open scoped Classical Topology
open ArmMenger Fan

variable {n r s t h : ℕ} {u : Config} {i j x y a b c : Site} {d : Bool}

def link (s t : ℕ) (u : Config) (d : Bool) (A B : Set Site) :=
  ∃ x ∈ A, ∃ y ∈ B, Walk (shellSites s t u d) x y

theorem upper (h : x ∈ boxAround i r) : latticeDist 0 x ≤ latticeDist 0 i + r :=
  (latticeDist_triangle 0 i x).trans (Nat.add_le_add (le_refl _) h)

theorem lower (h : x ∈ boxAround i r) : latticeDist 0 i ≤ latticeDist 0 x + r := by
  apply (latticeDist_triangle 0 x i).trans
  rw [latticeDist_comm x i]
  exact Nat.add_le_add (le_refl _) h

theorem relay (scale : Scales n r h s t) (clear : good n r h u)
    (hc : c ∈ row n r ∪ row (2*n) r) (hx : x ∈ gate r c) (hy : y ∈ gate r c)
    (far : a ∉ boxAround c (h+1)) (out : b ∉ boxAround c (h+1))
    (p : Walk (shellSites s t u d) x a) (q : Walk (shellSites s t u d) y b) :
    Walk (shellSites s t u d) x y := by
  have sub : shellSites s t u d ⊆ openSites (matching u d) := by
    rw [match_sites]
    exact fun _ e => e.1.2.2
  have path := join_gate scale.fine hx hy far out (p.mono sub) (q.mono sub) (clear c hc d)
  rw [match_sites] at path
  apply path.mono
  intro z hz
  have high := scale.high
  rw [mul_assoc] at high
  have low := scale.low
  have cases : latticeDist 0 c = n*r ∨ latticeDist 0 c = 2*(n*r) := by
    rcases Finset.mem_union.mp hc with left|right
    · exact Or.inl (row_dist left)
    exact Or.inr ((row_dist right).trans (mul_assoc ..))
  have dn := lower hz.2
  have up := upper hz.2
  have near : latticeDist 0 z ≤ t := by omega
  have dist : s < latticeDist 0 z := by omega
  refine ⟨⟨near,?_,hz.1⟩,dist.not_ge⟩
  intro eq
  simp [eq,latticeDist_self] at dist

theorem transfer (scale : Scales n r h s t) (clear : good n r h u)
    (left : i ∈ row n r) (right : j ∈ row (2*n) r)
    (hx : x ∈ gate r i) (hy : y ∈ gate r j)
    (inside : a ∈ rim (s+1)) (outside : b ∈ rim t)
    (p : Walk (shellSites s t u d) x a) (q : Walk (shellSites s t u d) y b) :
    link s t u d (gate r i) (gate r j) ↔ Walk (shellSites s t u d) a b := by
  refine ⟨?_,fun w => ⟨_,hx,_,hy,p.trans (w.trans q.symm)⟩⟩
  rintro ⟨z,hz,v,hv,route⟩
  have high := scale.high
  have rad := row_dist left
  have other := row_dist right
  rw [mul_assoc] at high other
  have gap := scale.gap
  have low := scale.low
  have fine := scale.fine
  change latticeDist 0 a = s+1 at inside
  change latticeDist 0 b = t at outside
  have fa : a ∉ boxAround i (h+1) := fun h => by have := lower h;omega
  have fb : b ∉ boxAround j (h+1) := fun h => by have := upper h;omega
  have fv : v ∉ boxAround i (h+1) := fun h => by have := upper h;have := lower hv;omega
  have fz : z ∉ boxAround j (h+1) := fun h => by have := lower h;have := upper hz;omega
  have l := relay scale clear (Finset.mem_union_left _ left) hx hz fa fv p route
  have r := relay scale clear (Finset.mem_union_right _ right) hy hv fb fz q route.symm
  exact p.symm.trans (l.trans (route.trans (r.symm.trans q)))

#print axioms transfer
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
