import KiwiLean.R404.Dec23PivotalPlaneTent
/-! An actual OPEN axial rhombus inside the round GPS annulus. Its lattice
sites use ceil(radius·mesh)-1, including the integer-boundary case. Its
Lebesgue counting density in this normalization is exactly 4b². -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set Filter MeasureTheory Real KiwiLean.R398.Arm
open scoped ENNReal Topology
def axialOpen (b:ℝ):Set ℂ := {z|axial z<b}
theorem axialOpen_open (b:ℝ):IsOpen (axialOpen b) := isOpen_lt continuous_axial continuous_const
theorem open_inside {b:ℝ}(small:b<1/8):axialOpen b⊆Metric.ball 0 (3/8:ℝ):=by
 intro z h
 change axial z<b at h
 rw [Metric.mem_ball,dist_zero_right]
 linarith only [norm_le_three_axial z,h,small]
def openSitesAt (t:ℝ):Finset Site:=box (⌈t⌉₊-1)
theorem openSitesAt_mem {b R:ℝ}(bp:0<b)(rp:0<R)(x:Site):x∈openSitesAt (b*R) ↔ mesh R x∈axialOpen b:=by
 have cp:0<⌈b*R⌉₊:=Nat.ceil_pos.mpr (mul_pos bp rp)
 change x∈box (⌈b*R⌉₊-1) ↔ axial (R⁻¹ • center x)<b
 rw [mem_box,axial_smul (inv_nonneg.mpr rp.le),axial_center,←div_eq_inv_mul,div_lt_iff₀ rp,←Nat.lt_ceil]
 omega
theorem open_count_density {b:ℝ}(bp:0<b):Tendsto (fun R:ℝ=>((openSitesAt (b*R)).card:ℝ)/R^2) atTop (𝓝 (4*b^2)):=by
 have tc:Tendsto (fun R:ℝ=>b*R) atTop atTop:=(tendsto_const_mul_atTop_of_pos bp).mpr tendsto_id
 have ceil:Tendsto (fun R:ℝ=>(⌈b*R⌉₊:ℝ)/(b*R)) atTop (𝓝 1):=tendsto_nat_ceil_div_atTop.comp tc
 have big:Tendsto (fun R:ℝ=>(⌈b*R⌉₊:ℝ)/R) atTop (𝓝 b):= by
   refine (show Tendsto (fun R:ℝ=>(⌈b*R⌉₊:ℝ)/(b*R)*b) atTop (𝓝 b) by simpa only [one_mul] using ceil.mul_const b).congr' ?_
   filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
   field_simp
 have inv:Tendsto (fun R:ℝ=>1/R) atTop (𝓝 0):=by simpa only [one_div] using (tendsto_inv_atTop_zero:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0))
 have hv:=((big.const_mul 2).sub inv).pow 2
 rw [sub_zero,show (2*b)^2=4*b^2 by ring] at hv
 refine hv.congr' ?_
 filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
 have cp:1≤⌈b*R⌉₊:=Nat.ceil_pos.mpr (mul_pos bp rp)
 change (2*((⌈b*R⌉₊:ℝ)/R)-1/R)^2= ((box (⌈b*R⌉₊-1)).card:ℝ)/R^2
 rw [card_box,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_sub cp,Nat.cast_ofNat,Nat.cast_one]
 field_simp
 ring
#print axioms open_count_density
#print axioms openSitesAt_mem
end KiwiLean.R404.Triangular.PivotalTest
