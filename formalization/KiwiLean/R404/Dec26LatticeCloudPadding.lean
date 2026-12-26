import KiwiLean.R404.Dec26DisconnectedPadding
import KiwiLean.R404.Dec25CorridorLiteralCCKRoom
import KiwiLean.R404.Dec25CorridorTerminalGauge
import KiwiLean.R404.TriangularRectangleWalkTrim

/-! No interpolation or change of diameter on the actual finite sample:
the occupied vertex cloud is connected by steps at most 2/R in the
physical Cartesian supremum metric. Thus the literal CCK two-point
sentinel is uniformly separated from every microscopic piece, including
the ones truncated at an arbitrary jagged domain boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Metric Relation TopologicalSpace RimRead.CCKRoom KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem actual_cartesian_step {R:ℝ}(rp:0<R){i j:Site}(h:adjacent i j):
    dist (cartCenter R i) (cartCenter R j)≤2/R:=by
  have xh:(i.1:ℝ)≤ j.1+1:=by exact_mod_cast adjacent_first_le_add_one (adjacent_symm h)
  have xl:(j.1:ℝ)≤ i.1+1:=by exact_mod_cast adjacent_first_le_add_one h
  have yh:(i.2:ℝ)≤ j.2+1:=by exact_mod_cast adjacent_second_le_add_one (adjacent_symm h)
  have yl:(j.2:ℝ)≤ i.2+1:=by exact_mod_cast adjacent_second_le_add_one h
  have yb: |(i.2:ℝ)-j.2|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have sq:Real.sqrt 3≤2:=by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · change |((i.1:ℝ)+i.2/2)/R-((j.1:ℝ)+j.2/2)/R|≤2/R
    rw [←sub_div,abs_div,abs_of_pos rp]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) rp.le
  change |(Real.sqrt 3*i.2/2)/R-(Real.sqrt 3*j.2/2)/R|≤2/R
  rw [←sub_div,abs_div,abs_of_pos rp]
  apply div_le_div_of_nonneg_right _ rp.le
  rw [show Real.sqrt 3*(i.2:ℝ)/2-Real.sqrt 3*j.2/2=Real.sqrt 3*((i.2:ℝ)-j.2)/2 by ring,
    abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by norm_num:(0:ℝ)<2)]
  nlinarith only [mul_le_mul_of_nonneg_left yb (Real.sqrt_nonneg 3),sq]

private theorem room_cloud_chains {E:Type*}[MetricSpace E](f:Site→E)(W:Set Site)(x:Site)
    {h:ℝ}(step:∀i j,adjacent i j→dist (f i) (f j)≤h):
    smallChains (f '' component W x) h:=by
  rintro _ ⟨a,wa,rfl⟩ _ ⟨b,wb,rfl⟩
  have WalkA:Walk W x a:=wa
  have WalkB:Walk W x b:=wb
  have w:=WalkA.symm.trans WalkB
  have basis:∀z,Walk W a z→z∈component W x:=fun z q=>WalkA.trans q
  obtain ⟨hstart,route⟩:=w
  clear wb WalkB
  induction route with
  | refl=>exact .refl
  | @tail y z pre edge ih=>
    exact ih.tail ⟨mem_image_of_mem f (basis z ⟨hstart,pre.tail edge⟩),step _ _ edge.1⟩

theorem actual_bag_padding_gap {R:ℝ}(rp:0<R)(W:Set Site)(fw:W.Finite)(d:ℝ)
    (u v:ℝ×ℝ){r:ℝ}(apart:2*r+2/R≤dist u v):
    ∀C∈roomBag (cartCenter R) W fw d,r≤dist C (twoPoint u v):=by
  rintro C ⟨i,rfl⟩
  exact finite_chain_padding_gap _ u v (by positivity) apart
    (room_cloud_chains (cartCenter R) W i.val (fun _ _=>actual_cartesian_step rp))

#print axioms actual_cartesian_step
#print axioms actual_bag_padding_gap
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
