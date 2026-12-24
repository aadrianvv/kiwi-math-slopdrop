import KiwiLean.R404.HalfArm
import KiwiLean.R404.TriangularRectPivotalPaths
import KiwiLean.R404.TriangularContourBoxes

/-! A path from a boundary patch that cannot be anchored to the bottom
side forces a cap of the other colour. Pad the side by one row and wire
the three other sides together. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set KiwiLean.R398.Arm Pivotal
open KiwiLean.R398 (flipColors)
open scoped Classical

variable {c : Site} {h H r : ℕ} {ω : Config}

def apron (c : Site) (r : ℕ) :=
  axisRectangle (c.1-r-1) (c.2-1) (2*r+2) (r+1)

theorem dist_formula (c z : Site) :
    latticeDist c z = max (z.1-c.1).natAbs (z.2-c.2).natAbs := rfl

theorem apron_iff {z : Site} : z ∈ apron c r ↔
    c.1-r-1 ≤ z.1 ∧ z.1 ≤ c.1+r+1 ∧ c.2-1 ≤ z.2 ∧ z.2 ≤ c.2+r := by
  simp only [apron,axisRectangle,mem_prod,mem_Icc]
  omega

/-- A left-to-right cap avoiding the true arm and the upper rim must
pass through the vertical segment just below its starting site. -/
theorem cap_hits {A : Set Site} {l d a b : Site}
    (inside : A ⊆ apron c r)
    (rim : ∀ z ∈ A, c.2 ≤ z.2 → latticeDist c z ≠ r)
    (avoid : ∀ z ∈ A, z ∉ openSites ω ∩ area c r)
    (left : l.1 = c.1-r-1) (right : d.1 = c.1+r+1)
    (cap : Walk A l d) (stop : latticeDist c b = r)
    (arm : Walk (openSites ω ∩ area c r) a b) :
    ∃ z ∈ A, z.1 = a.1 ∧ c.2-1 ≤ z.2 ∧ z.2 ≤ a.2 := by
  have ha : c.2 ≤ a.2 := arm.1.2.1
  have hb : c.2 ≤ b.2 := (Walk.target_mem arm).2.1
  have da : latticeDist c a ≤ r := arm.1.2.2
  rw [dist_formula] at da
  have db := stop
  rw [dist_formula] at db
  let L : Set Site := {a.1} ×ˢ Icc (c.2-1) a.2
  let T : Set Site := {b.1} ×ˢ Icc b.2 (c.2+r)
  let M := openSites ω ∩ area c r
  let U := L ∪ M ∪ T
  have extend : U ⊆ apron c r := by
    intro z hz
    rw [apron_iff]
    rcases hz with (low | mid) | top
    · change z.1 = a.1 ∧ c.2-1 ≤ z.2 ∧ z.2 ≤ a.2 at low
      omega
    · have lo : c.2 ≤ z.2 := mid.2.1
      have bound : latticeDist c z ≤ r := mid.2.2
      rw [dist_formula] at bound
      omega
    change z.1 = b.1 ∧ b.2 ≤ z.2 ∧ z.2 ≤ c.2+r at top
    omega
  have low : Walk L (a.1,c.2-1) a :=
    walk_integer_column (mem_singleton _) ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩
  have high : Walk T b (b.1,c.2+r) :=
    walk_integer_column (mem_singleton _) ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩
  have rising : Walk U (a.1,c.2-1) (b.1,c.2+r) :=
    ((low.mono (show L ⊆ U from fun _ x => .inl (.inl x))).trans
      (arm.mono (fun _ x => Or.inl (Or.inr x)))).trans (high.mono subset_union_right)
  obtain ⟨z,zA,zU⟩ := perpendicular_walks_meet (by omega : 0 < 2*r+2)
    inside extend left (by omega) rfl (by dsimp; omega) cap rising
  have hit := Walk.target_mem zA
  rcases Walk.target_mem zU with (u | m) | t
  · exact ⟨z,hit,u⟩
  · exact (avoid z hit m).elim
  change z.1 = b.1 ∧ b.2 ≤ z.2 ∧ z.2 ≤ c.2+r at t
  exact (rim z hit (by omega) (by rw [dist_formula]; omega)).elim

private theorem placed_hex (x y : ℤ) {w h : ℕ} (wp : 0 < w) (hp : 0 < h) (ω : Config) :
    ω ∈ horizontalRect x y w h ∨ flipColors ω ∈ verticalRect x y w h := by
  let d : Site := (x,y)
  have hits (z : Site) (hz : z ∈ axisRectangle 0 0 w h) :
      d+z ∈ axisRectangle x y w h := by
    simp only [axisRectangle,mem_prod,mem_Icc] at hz
    change (x ≤ x+z.1 ∧ x+z.1 ≤ x+w) ∧ (y ≤ y+z.2 ∧ y+z.2 ≤ y+h)
    omega
  rcases hex_rectangle_crossing_dichotomy w h wp hp (shiftConfig d ω) with
    ⟨l,u,hl,hu,P⟩ | ⟨b,t,hb,ht,P⟩
  · refine .inl ⟨d+l,d+u,by change x+l.1 = x; omega,by change x+u.1 = x+w; omega,
      P.add_left d ?_⟩
    exact fun z hz => ⟨hz.1,hits z hz.2⟩
  refine .inr ⟨d+b,d+t,by change y+b.2 = y; omega,by change y+t.2 = y+h; omega,
    P.add_left d ?_⟩
  exact fun z hz => ⟨hz.1,hits z hz.2⟩

private def paint (c : Site) (H r : ℕ) (ω : Config) : Config :=
  fun z => if z.2 < c.2 then decide ((H:ℤ) < |z.1-c.1|) else
    if latticeDist c z < r then ω z else decide (r < latticeDist c z)

private theorem anchor (size : H+2 ≤ r)
    (vert : flipColors (paint c H r ω) ∈ verticalRect (c.1-r-1) (c.2-1) (2*r+2) (r+1)) :
    flipColors ω ∈ reach c (H+1) (r-1) true := by
  obtain ⟨b,t,hb,ht,P⟩ := vert
  rcases P.symm.stay_or_first_exit (D:={z | c.2 ≤ z.2}) (by change c.2 ≤ t.2; omega)
    with stayed | ⟨u,v,track,step,white,out⟩
  · have : c.2 ≤ b.2 := (Walk.target_mem stayed).2
    omega
  have vl : v.2 < c.2 := not_le.mp out
  have vu : c.2 ≤ u.2 := (Walk.target_mem track).2
  have d := adjacent_latticeDist_le_one step
  rw [dist_formula] at d
  have wide : |v.1-c.1| ≤ H := by
    have e : (!paint c H r ω v) = true := white.1
    simpa [paint,vl] using e
  rw [← Int.natCast_natAbs] at wide
  have inside : latticeDist c u ≤ H+1 := by rw [dist_formula]; omega
  have far : t ∉ boxAround c (r-1) := by
    change ¬latticeDist c t ≤ r-1
    rw [dist_formula]
    omega
  obtain ⟨q,hq,W⟩ := walk_first_hit_radius_prefix track.symm
    (show u ∈ boxAround c (r-1) from inside.trans (by omega)) far
  refine ⟨u,inside,fun _ => by omega,q,hq,W.mono ?_⟩
  rintro z ⟨⟨⟨col,_⟩,low⟩,sm⟩
  refine ⟨?_,low,sm⟩
  have ok : latticeDist c z < r := lt_of_le_of_lt (show latticeDist c z ≤ r-1 from sm) (by omega)
  change (!paint c H r ω z) = true at col
  change (!ω z) = true
  simpa only [paint,ite_eq_right (not_lt.mpr (show c.2 ≤ z.2 from low)),ite_eq_left ok] using col

theorem spare_or_anchor (wide : h < H) (size : H+2 ≤ r)
    (arm : ω ∈ reach c h r) (other : flipColors ω ∈ reach c h r) :
    flipColors ω ∈ reach c (H+1) (r-1) true ∨
      ω ∈ disjointColorOccurrence (reach c h r) (reach c (h+1) H) := by
  rcases placed_hex (c.1-r-1) (c.2-1) (by omega : 0 < 2*r+2)
    (by omega : 0 < r+1) (paint c H r ω) with ⟨l,d,hl,hd,P⟩ | vert
  case inr => exact .inl (anchor size vert)
  right
  obtain ⟨p,simple,cov⟩ := exists_simple_walk P
  let A := {z | z ∈ p.support}
  have track : Walk A l d := by
    have w := walk_interval p (Nat.zero_le p.length) le_rfl
    rw [p.getVert_zero,p.getVert_length] at w
    exact w.mono (by rintro _ ⟨i,_,rfl⟩; exact p.getVert_mem_support i)
  have col (z : Site) (hz : z ∈ A) : paint c H r ω z = true := (cov _ hz).1
  have rim (z : Site) (hz : z ∈ A) (up : c.2 ≤ z.2) : latticeDist c z ≠ r := by
    intro e
    simpa [paint,not_lt.mpr up,e] using col z hz
  have avoid (z : Site) (hz : z ∈ A) (hit : z ∈ openSites (flipColors ω) ∩ area c r) : False := by
    have up : c.2 ≤ z.2 := hit.2.1
    have lt : latticeDist c z < r := lt_of_le_of_ne hit.2.2 (rim z hz up)
    have yes : ω z = true := by simpa [paint,not_lt.mpr up,lt] using col z hz
    have no : (!ω z) = true := hit.1
    rw [yes] at no
    contradiction
  obtain ⟨a,ha,_,b,hb,w⟩ := other
  obtain ⟨z,hz,eq,lo,hi⟩ := cap_hits (fun _ hx => (cov _ hx).2) rim avoid
    hl (by omega) track hb w
  have bound : latticeDist c a ≤ h := ha
  rw [dist_formula] at bound
  have high (x : Site) (hx : x ∈ A) (narrow : |x.1-c.1| ≤ H) : c.2 ≤ x.2 := by
    by_contra! h
    simpa [paint,h,not_lt.mpr narrow] using col x hx
  have near : latticeDist c z ≤ h := by
    have := high z hz (by rw [← Int.natCast_natAbs]; omega)
    rw [dist_formula]
    omega
  refine spare_of_cap wide (by omega) simple ?_ ?_ ?_ ⟨z,hz,near⟩ arm
  · change ¬latticeDist c l ≤ H; rw [dist_formula]; omega
  · change ¬latticeDist c d ≤ H; rw [dist_formula]; omega
  intro i hi sm
  have small : latticeDist c i ≤ H := sm
  have up := high i hi (by rw [← Int.natCast_natAbs]; rw [dist_formula] at small; omega)
  refine ⟨?_,up,sm⟩
  change ω i = true
  simpa only [paint,ite_eq_right (not_lt.mpr up),ite_eq_left (show latticeDist c i < r by omega)]
    using col i hi

#print axioms spare_or_anchor
end KiwiLean.R404.Triangular.Shore
