import KiwiLean.R404.Dec25CorridorHomotheticRooms
import KiwiLean.R404.Dec25CorridorClippedPaint
import Mathlib.Algebra.Order.Floor.Ring

/-! Converse to the exposed-edge bound. At each genuine two-sided boundary
point of an open region, for every fine enough mesh there is an actual
in-out adjacent lattice edge arbitrarily close to it. This uses a walk
in a coordinate interval, not a presumed Hausdorff limit of the digitizations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Corridor Metric Set Filter
open scoped Topology

def axialFloor (R:ℝ)(u:ℝ×ℝ) : Site := (⌊R*u.1⌋,⌊R*u.2⌋)
theorem axialFloor_tendsto (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)(u:ℝ×ℝ) :
    Tendsto (fun n=>axialAt (R n) (axialFloor (R n) u)) atTop (𝓝 u) := by
  have inv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp inf
  have axis (x:ℝ):Tendsto (fun n=>(⌊R n*x⌋:ℝ)/(R n)) atTop (𝓝 x):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n=>x-(R n)⁻¹) atTop (𝓝 x) by simpa using tendsto_const_nhds.sub inv)
      tendsto_const_nhds
    · intro n
      apply (le_div_iff₀ (rp n)).mpr
      rw [sub_mul,inv_mul_cancel₀ (rp n).ne']
      linarith only [Int.lt_floor_add_one (R n*x),mul_comm x (R n)]
    · intro n
      exact (div_le_iff₀ (rp n)).mpr (by simpa only [mul_comm x (R n)] using Int.floor_le (R n*x))
  exact (axis u.1).prodMk_nhds (axis u.2)

private theorem between_ball_axis {R c e:ℝ}(p:0<R){a z b:ℤ}
    (l:min a b≤z)(u:z≤max a b)(fa: |(a:ℝ)/R-c|<e)(fb: |(b:ℝ)/R-c|<e) :
    |(z:ℝ)/R-c|<e := by
  rcases abs_lt.mp fa with ⟨la,ha⟩
  rcases abs_lt.mp fb with ⟨lb,hb⟩
  have lift {x y:ℤ}(h:x≤y):(x:ℝ)/R≤(y:ℝ)/R:=div_le_div_of_nonneg_right (by exact_mod_cast h) p.le
  rcases le_total a b with h|h
  · rw [min_eq_left h] at l; rw [max_eq_right h] at u
    exact abs_lt.mpr ⟨by linarith only [la,lift l],by linarith only [hb,lift u]⟩
  · rw [min_eq_right h] at l; rw [max_eq_left h] at u
    exact abs_lt.mpr ⟨by linarith only [lb,lift l],by linarith only [ha,lift u]⟩

private theorem between_ball {R:ℝ}(p:0<R){c:ℝ×ℝ}{ε:ℝ}{x z y:Site}
    (xok:axialAt R x∈ball c ε)(yok:axialAt R y∈ball c ε)(bt:coordBetween x z y):
    axialAt R z∈ball c ε := by
  simp only [mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] at xok yok ⊢
  exact ⟨between_ball_axis p bt.1 bt.2.1 xok.1 yok.1,
    between_ball_axis p bt.2.2.1 bt.2.2.2 xok.2 yok.2⟩

theorem frontier_hits_discrete_side {U:Set (ℝ×ℝ)}(op:IsOpen U){z:ℝ×ℝ}
    (inner:z∈closure U)(outer:z∈closure ((closure U)ᶜ))
    (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop){ε:ℝ}(pos:0<ε) :
    ∀ᶠ n in atTop,∃x y:Site, adjacent x y ∧ axialAt (R n) x∈U ∧ axialAt (R n) y∉U ∧
      axialAt (R n) x∈ball z ε ∧ axialAt (R n) y∈ball z ε := by
  obtain ⟨a,ain,ad⟩:=Metric.mem_closure_iff.mp inner ε pos
  obtain ⟨b,bout,bd⟩:=Metric.mem_closure_iff.mp outer ε pos
  have ba:a∈ball z ε:=by simpa only [mem_ball,dist_comm a z] using ad
  have bb:b∈ball z ε:=by simpa only [mem_ball,dist_comm b z] using bd
  have am:= (axialFloor_tendsto R rp inf a).eventually ((op.inter isOpen_ball).mem_nhds ⟨ain,ba⟩)
  have bm:= (axialFloor_tendsto R rp inf b).eventually ((isClosed_closure.isOpen_compl.inter isOpen_ball).mem_nhds ⟨bout,bb⟩)
  filter_upwards [am,bm] with n aok bok
  let W: Set Site:=axialAt (R n) ⁻¹' ball z ε
  let D: Set Site:=axialAt (R n) ⁻¹' U
  have path:Walk W (axialFloor (R n) a) (axialFloor (R n) b):=
    walk_in_coordinate_interval _ _ _ (fun _ h=>between_ball (rp n) aok.2 bok.2 h)
  rcases path.stay_or_first_exit (D:=D) aok.1 with full|⟨x,y,w,adj,wy,yd⟩
  · exact (bok.1 (subset_closure full.target_mem.2)).elim
  · exact ⟨x,y,adj,w.target_mem.2,yd,w.target_mem.1,wy⟩

#print axioms axialFloor_tendsto
#print axioms frontier_hits_discrete_side
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

