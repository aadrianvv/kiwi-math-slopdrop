import KiwiLean.R404.RingRimWalkGrid
import KiwiLean.R404.RingUniformTipArms
/-! # A monochromatic path cannot run a fixed angular distance along a vanishing rim
This applies uniformly to arbitrarily rough finite simply connected hexagons domains.
The number of possible exceptional arms is fixed BEFORE choosing their small radius. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Filter MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
open scoped Topology
def rimWander {V:Set Site} (D:Pointed V) (width trip:ℝ) : Set Config :=
  {w| ∃x y, Walk ((openSites w∩V)∩{v|1-width≤‖D.relative (center v)‖}) x y ∧
        trip≤dist (D.relative (center x)) (D.relative (center y))}

theorem chart_center_bound {V:Set Site} (D:Pointed V) {x:Site} (vx:x∈V) : ‖D.relative (center x)‖≤1 := by
  rw [relative,norm_mul,norm_inv,D.unit,inv_one,one_mul]
  apply mem_closedBall_zero_iff.mp
  apply D.toDiskMap.project_closure
  rw [closure_tiles]
  exact mem_union.mpr ⟨x,vx,center_tile _⟩
theorem chart_center_step {V:Set Site} (D:Pointed V) {x y:Site} (vx:x∈V) (vy:y∈V) (adj:adjacent x y) :
    dist (D.relative (center x)) (D.relative (center y))≤2*(tileConstant*(radius V)^(-holder)) := by
  rw [D.relative_dist]
  have one:=D.toDiskMap.power_mesh x vx (center x) (center_tile _) (middle x y) (middle_tile adj)
  have two:=D.toDiskMap.power_mesh y vy (middle x y) (by rw [middle_swap];exact middle_tile (adjacent_symm adj))
    (center y) (center_tile _)
  exact (dist_triangle _ (D.project (middle x y)) _).trans (by linarith only [one,two])

theorem uniform_rim_wander (rings:RingGap) {b ep:ℝ} (bp:0<b) (b1:b≤1/50) (pos:0<ep) :
    ∃ d M:ℝ,0<d ∧ ∀ {V:Set Site},Domain V → M≤radius V → ∀ D:Pointed V,
      (siteLaw critical).real (D.rimWander d b)<ep := by
  classical
  obtain ⟨T,U,unit,split,grid⟩:=rim_sentinel_grid bp
  let c:=(U.card:ℝ)
  have cp:0<c+1:=by dsimp [c];positivity
  let e:=ep/(c+1)
  have en:0<e:=div_pos pos cp
  obtain ⟨h,L,hp,prices⟩:=small_tip_arms rings (half_pos bp) (by linarith only [b1]) en
  obtain ⟨d,dp,near⟩:=grid h hp
  have vanish:Tendsto (fun m:ℝ=>2*(tileConstant*m^(-holder))) atTop (𝓝 0):=by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant).const_mul (2:ℝ)
  obtain ⟨A,bound⟩:=eventually_atTop.mp (vanish.eventually_lt_const dp)
  refine ⟨d,max L A,dp,?_⟩
  intro V dom vm D
  have lm:=(max_le_iff.mp vm)
  have sub:D.rimWander d b⊆⋃i:U, arm V (D.tipDist i.val.arg) h (b/2):=by
    rintro w ⟨x,y,path,far⟩
    obtain ⟨u,mem,hit⟩:=collar_witness (V:=V) (fun u=>D.relative (center u)) dp.le T U split near
     (fun _ hx=>D.chart_center_bound hx)
     (fun _ hx _ hy adj=>(D.chart_center_step hx hy adj).trans (bound _ lm.2).le) path far
    refine mem_iUnion.mpr ⟨⟨u,mem⟩,?_⟩
    change w∈arm V (fun v=>dist (D.relative (center v)) (direction u.arg)) h (b/2)
    rwa [Boundary.argument (unit _ mem)]
  have pay:∀i:U,(siteLaw critical).real (arm V (D.tipDist i.val.arg) h (b/2))≤e:=
    fun i=>(prices dom lm.1 D i.val.arg).le
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈Finset.univ)=>(pay i))
  have gap:c*e<ep:=by
    have eq:=(div_mul_cancel₀ ep cp.ne')
    change ep/(c+1)*(c+1)=ep at eq
    dsimp only [e]
    nlinarith only [eq,en]
  refine (measureReal_mono sub).trans_lt ((measureReal_iUnion_fintype_le ..).trans_lt (sum.trans_lt ?_))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] using gap
#print axioms chart_center_step
#print axioms uniform_rim_wander
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
