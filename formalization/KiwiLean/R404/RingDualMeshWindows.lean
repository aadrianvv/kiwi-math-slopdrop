import KiwiLean.R404.RingPortTolerances
/-! # Geometry tolerances for passing from all touched boundary edges to open midpoint banks -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Filter Real
open scoped Topology
theorem large_dual_mesh {g cut C γ:ℝ} (gp:0<g) (cp:0<cut) (gam:0<γ) :
    ∃ M:ℝ,∀m≥M, let e:=C*m^(-γ)
      9*e≤cut ∧ portRadius g+e≤g/8 ∧
      ∀s:ℝ,10*s≤1/4 → 10*s+e<1 ∧ portRadius g≤1-(10*s+2*e) := by
  let u:=min (cut/9) (portRadius g)
  have up : 0<u := lt_min (div_pos cp (by norm_num)) (portRadius_pos gp)
  have f : Tendsto (fun m:ℝ => C*m^(-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop gam).const_mul C
  obtain ⟨M,ok⟩:=eventually_atTop.mp (f.eventually (gt_mem_nhds up))
  refine ⟨M,?_⟩
  intro m big
  have fe : C*m^(-γ)<u := ok m big
  have c := fe.trans_le (min_le_left (cut/9) (portRadius g))
  have p := fe.trans_le (min_le_right (cut/9) (portRadius g))
  have r : portRadius g≤g/16 := min_le_left .. 
  have n : portRadius g≤1/100 := min_le_right ..
  exact ⟨by linarith only [c],by linarith only [p,r],
    fun s hs=>⟨by linarith only [hs,n,p],by linarith only [hs,n,p]⟩⟩
#print axioms large_dual_mesh
end KiwiLean.R404.RingTransfer
