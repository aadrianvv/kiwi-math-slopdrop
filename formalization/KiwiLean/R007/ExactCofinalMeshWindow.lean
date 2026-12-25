import KiwiLean.R007.ActualSideTarget
/-! Scalar cofinal selection for the two true saddle coordinates.
One mesh controls both moving Durfee sides and their normalized drift. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
theorem cofinal_mesh_window {b c B v:ℝ} (cp:0<c)(bl:1/2<b)(br:b<1)
    (M u:ℕ→ℝ)(mp:∀k,0<M k)(lt0:Tendsto M atTop atTop)(d e:ℕ→ℕ)
    (dconv:Tendsto (fun k=>(d k:ℝ)/M k) atTop (𝓝 b))
    (econv:Tendsto (fun k=>(e k:ℝ)/M k) atTop (𝓝 b))(U:Tendsto u atTop (𝓝 v)):
    ∃ (γ:ℝ) (G:ℕ),0<G ∧ (b-1/4)/(G:ℝ)≤γ ∧ γ*B≤c/4 ∧
    ∀ᶠ k in atTop,32≤M k ∧ 1/M k≤γ ∧
      (M k/2≤(d k:ℝ) ∧ (d k:ℝ)≤M k) ∧ (M k/2≤(e k:ℝ) ∧ (e k:ℝ)≤M k) ∧
      |((min (d k) (e k):ℕ):ℝ)/M k-b|≤γ ∧ 3*γ*|u k|≤3/4:=by
  have ab:(1/4:ℝ)<b:=by linarith
  let D:=|v|+1
  have dp:0<D:=add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let γ:=min (c/(4*(|B|+1))) (1/(4*D))
  have gpos:0<γ:=lt_min (div_pos cp (by positivity)) (by positivity)
  have bill:γ*B≤c/4:=by
    have H:γ*(4*(|B|+1))≤c:=(le_div_iff₀ (by positivity)).mp (min_le_left ..)
    have E:=mul_le_mul_of_nonneg_left (le_abs_self B) gpos.le
    nlinarith only[H,E,gpos]
  have small:3*γ*D≤3/4:=by
    have H:γ*(4*D)≤1:=(le_div_iff₀ (by positivity)).mp (min_le_right ..)
    nlinarith only[H]
  obtain ⟨G,largeG⟩:=exists_nat_gt ((b-1/4)/γ+1)
  have gp:0<G:=by exact_mod_cast (show (0:ℝ)<G by linarith only[largeG,div_nonneg (sub_nonneg.mpr ab.le) gpos.le])
  have fine:(b-1/4)/(G:ℝ)≤γ:=by
    have l:(b-1/4)/γ≤(G:ℝ):=by linarith only[largeG]
    rw [div_le_iff₀ (Nat.cast_pos.mpr gp)]
    simpa only[mul_comm γ (G:ℝ)] using (div_le_iff₀ gpos).mp l
  have win(v:ℕ→ℕ)(V:Tendsto (fun k=>(v k:ℝ)/M k) atTop (𝓝 b)):
      ∀ᶠ k in atTop,M k/2≤(v k:ℝ) ∧ (v k:ℝ)≤M k ∧ |(v k:ℝ)/M k-b|≤γ:=by
    filter_upwards [V.eventually (lt_mem_nhds bl),V.eventually (gt_mem_nhds br),
        (Metric.tendsto_nhds.mp V) γ gpos] with k l h z
    refine ⟨?_,?_,?_⟩
    · have R:1/2*M k<(v k:ℝ):=(lt_div_iff₀ (mp k)).mp l;linarith only[R]
    · simpa only [one_mul] using ((div_lt_iff₀ (mp k)).mp h).le
    · simpa only[Real.dist_eq] using z.le
  have drain:Tendsto (fun k=>1/M k) atTop (𝓝 0):=tendsto_const_nhds.div_atTop lt0
  refine ⟨γ,G,gp,fine,bill,?_⟩
  filter_upwards [lt0.eventually_ge_atTop 32,drain.eventually (gt_mem_nhds gpos),
    win d dconv,win e econv,U.abs.eventually (gt_mem_nhds (show |v|<D from lt_add_one _))] with k big gg wd we smallU
  have near:|((min (d k) (e k):ℕ):ℝ)/M k-b|≤γ:=by
    rcases le_total (d k) (e k) with l|l
    · simpa only[min_eq_left l] using wd.2.2
    · simpa only[min_eq_right l] using we.2.2
  have hu:3*γ*|u k|≤3/4:=(mul_le_mul_of_nonneg_left smallU.le (by positivity)).trans small
  exact ⟨big,gg.le,⟨wd.1,wd.2.1⟩,⟨we.1,we.2.1⟩,near,hu⟩
#print axioms cofinal_mesh_window
end KiwiLean.R007.BlockFourier.MacroBridge

