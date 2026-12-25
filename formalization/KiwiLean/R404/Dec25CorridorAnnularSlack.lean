import KiwiLean.R404.Dec25CorridorRoundedCenters

/-! Fixed annuli with positive slack eventually sandwich actual moving
digitizations. The inner square is rounded down in axial units; the
outer disk is rounded through the Euclidean site norm; the units are
not silently identified. All rounding and chart shifts cost O(1)
lattice layers, uniformly in the chosen sequence of real meshes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter
open scoped Topology

theorem eventual_linear_clearance (R:ℕ→ℝ)(inf:Tendsto R atTop atTop)
    {a b:ℝ}(gap:a<b)(c:ℝ):∀ᶠ n in atTop,a*R n+c<b*R n:=by
  have large:Tendsto (fun n=>(b-a)*R n) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr gap)).mpr inf
  filter_upwards [large.eventually (eventually_gt_atTop c)] with n h
  linarith only [h]

theorem annular_slack (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    {i j v u:ℝ}(ipos:0 < i)(ij:i < j)(wide:2*j < v)(vu:v < u)(C B:ℕ)
    (a b:ℕ→Site)(slip:∀n,latticeDist (a n) (b n)≤C):
    ∀ᶠ n in atTop,1≤⌊i*R n⌋₊ ∧ ⌊i*R n⌋₊+latticeDist (a n) (b n)≤⌊j*R n⌋₊ ∧
       2*((⌊j*R n⌋₊:ℝ)+1+latticeDist (a n) (b n))+1<u*R n ∧
       v*R n+euclideanRadius (b n-a n)≤u*R n ∧
       2*((⌊i*R n⌋₊:ℝ)+2+B)<u*R n ∧ 2*((⌊j*R n⌋₊:ℝ)+2+B)<v*R n :=by
  have pi:Tendsto (fun n=>i*R n) atTop atTop:=(tendsto_const_mul_atTop_of_pos ipos).mpr inf
  have jpos:=ipos.trans ij
  have g : 2*i < u:=by linarith
  filter_upwards [pi.eventually (eventually_ge_atTop (1:ℝ)),eventual_linear_clearance R inf ij (C+2),
    eventual_linear_clearance R inf (wide.trans vu) (2*(C:ℝ)+4),eventual_linear_clearance R inf vu (2*(C:ℝ)+1),
    eventual_linear_clearance R inf g (2*(B:ℝ)+5),eventual_linear_clearance R inf wide (2*(B:ℝ)+5)] with n one inner w outer b0 b1
  have fi: (⌊i*R n⌋₊:ℝ)≤ i*R n:=Nat.floor_le (mul_nonneg ipos.le (rp n).le)
  have fj: (⌊j*R n⌋₊:ℝ)≤ j*R n:=Nat.floor_le (mul_nonneg jpos.le (rp n).le)
  have d: (latticeDist (a n) (b n):ℝ)≤C:=by exact_mod_cast slip n
  have radius:=euclidean_slide (a := a n) (b := b n)
  refine ⟨(Nat.one_le_floor_iff _).mpr one,?_,?_,?_,?_,?_⟩
  · have h: (⌊i*R n⌋₊:ℝ)+(latticeDist (a n) (b n):ℝ)≤(⌊j*R n⌋₊:ℝ):=by
      linarith only [fi,d,inner,Nat.lt_floor_add_one (j*R n)]
    exact_mod_cast h
  · linarith only [fj,d,w]
  · linarith only [radius,d,outer]
  · linarith only [fi,b0]
  · linarith only [fj,b1]

#print axioms annular_slack
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end




