import KiwiLean.R404.PivotalCorePrice
import KiwiLean.R404.PivotalUniform
import KiwiLean.R398.Dec23CriticalColorReversal

/-! # A short marked side forces a separate outer arm

Regardless of its color, a short side of the pivotal quadrilateral
must connect to the central box. Stop immediately before entering
the box, so that this test only uses the exterior colors. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real MeasureTheory KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

variable {V A : Set Site} {D : Pointed V} {ω : Config} {col : Bool}
    {a b c d ε : ℝ} {t : ℕ}

def viewColor (c : Bool) (ω : Config) : Config := if c then ω else KiwiLean.R398.flipColors ω

theorem viewColor_open {x : Site} (h : ω x = col) : x ∈ openSites (viewColor col ω) := by
  cases col <;> simp [viewColor,openSites,KiwiLean.R398.flipColors,h]

theorem Passage.reverse (p : Passage D ω col a b c d) : Passage D ω col c d a b := by
  obtain ⟨x,y,path,miss,u,v⟩ := p.crosses
  exact ⟨y,x,path.symm,fun w => miss w.symm,v,u⟩

theorem side_start {x : Site} (mesh : D.Mesh ε) (hx : x ∈ V)
    (hit : ∃ s ∈ Icc a b, D.edge s ∈ tile x) (short : b-a ≤ ε) :
    (D.repoint a).coord x ≤ 2*ε := by
  obtain ⟨s,hs,h⟩ := hit
  have cmp := mesh x hx _ (center_tile _) _ h
  have eq : D.project (D.edge s) = D.d * Boundary.direction s := D.left (D.closed s)
  rw [eq] at cmp
  change dist (D.project (center x)) (D.d * Boundary.direction a) ≤ _
  refine (dist_triangle _ (D.d * Boundary.direction s) _).trans ?_
  have step : dist (D.d * Boundary.direction s) (D.d * Boundary.direction a) ≤ ε := by
    rw [dist_eq_norm,← mul_sub,norm_mul,D.unit,one_mul,← dist_eq_norm]
    exact (Boundary.upper s a).trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith only [hs.2,short])
  linarith only [step,cmp]

theorem outside_end (D : Pointed V) {i j : Site} (room : 2*(t:ℝ)+1 ≤ legRatio * radius V)
    (near : j ∈ boxAround 0 t) (adj : adjacent i j) : 1/2 ≤ D.coord i := by
  have low : (latticeDist 0 j:ℝ) ≤ t := by exact_mod_cast (show latticeDist 0 j ≤ t from near)
  have size := euclideanRadius_le_two_latticeDist_zero j
  have le : ‖center i‖ ≤ legRatio * radius V := by
    have cmp := dist_triangle (center i) (center j) 0
    rw [dist_zero_right,dist_zero_right,unit_distance adj,center_norm j] at cmp
    linarith only [room,low,cmp,size]
  have small := (leg_error D.toDiskMap le).2.2
  have large := dist_triangle D.d (D.project (center i)) 0
  rw [dist_zero_right,dist_zero_right,D.unit,dist_comm D.d] at large
  change ‖D.project (center i)‖ ≤ 1/10 at small
  unfold Pointed.coord
  linarith only [large,small]

theorem Passage.outer (p : Passage D ω col a b c d)
    (room : 2*(t:ℝ)+1 ≤ legRatio * radius V) (mesh : D.Mesh ε)
    (tiny : ε ≤ 1/100) (short : b-a ≤ ε) :
    viewColor col ω ∈ arm (V \ boxAround 0 t) (D.repoint a).coord (2*ε) (√ε) := by
  obtain ⟨x,y,path,miss,u,_⟩ := p.crosses
  have r : 2*(t:ℝ)+1 ≤ radius V / 1024 := by
    unfold legRatio at room
    linarith only [room,D.toDiskMap.pos]
  obtain ⟨s,hs,hit⟩ := u
  have start := boundary_far r hit
  rcases path.stay_or_first_exit (show x ∈ (boxAround 0 t)ᶜ from start) with stay|out
  · exfalso
    apply miss
    apply stay.mono
    rintro z ⟨hz,off⟩
    refine ⟨hz,?_⟩
    intro eq
    apply off
    rw [show z = 0 from eq]
    simp [boxAround,latticeDist_self]
  obtain ⟨i,j,walk,adj,_,inside⟩ := out
  have last := outside_end (D.repoint a) room (not_not.mp inside) adj
  refine ⟨x,i,side_start mesh path.1.1 ?_ short,
    (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [tiny]⟩).trans last,?_⟩
  · exact ⟨s,hs,hit⟩
  apply walk.mono
  rintro z ⟨⟨hz,h⟩,off⟩
  have ne : z ≠ 0 := by rintro rfl;exact off (by simp [boxAround,latticeDist_self])
  exact ⟨viewColor_open (h.resolve_left ne),hz,off⟩

#print axioms Passage.outer
end KiwiLean.R404.Triangular.PivotalAngle
