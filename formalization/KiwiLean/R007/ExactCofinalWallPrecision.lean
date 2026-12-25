import KiwiLean.R007.ExactCofinalMeshWindow
/-! Width, wall displacement and weighted error can be tuned in this
order independently of the two convergent, unbounded side sequences. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
theorem cofinal_wall_precision {b r ε B v:ℝ}(rp:0<r)(ep:0<ε)(bl:1/2<b)(br:b<1)
    (M u:ℕ→ℝ)(mp:∀k,0<M k)(lt0:Tendsto M atTop atTop)(d e:ℕ→ℕ)
    (dconv:Tendsto (fun k=>(d k:ℝ)/M k) atTop (𝓝 b))
    (econv:Tendsto (fun k=>(e k:ℝ)/M k) atTop (𝓝 b))(U:Tendsto u atTop (𝓝 v)):
    ∃γ:ℝ,γ*B≤ε ∧ ∀ᶠ (G:ℕ) in atTop,0<G ∧ (b-1/4)/(G:ℝ)≤γ ∧
    ∀ᶠ k in atTop,32≤M k ∧ 1/M k≤γ ∧
      (M k/2≤(d k:ℝ) ∧ (d k:ℝ)≤M k) ∧ (M k/2≤(e k:ℝ) ∧ (e k:ℝ)≤M k) ∧
      |((min (d k) (e k):ℕ):ℝ)/M k-b|≤γ ∧ 3*γ*|u k|≤3*r/4:=by
  obtain ⟨γ,G₀,gp,fine,bill,win⟩:=cofinal_mesh_window (B:=B) (show 0<4*ε by positivity)
      bl br M (fun k=>u k/r) mp lt0 d e dconv econv (U.div_const r)
  have fee:γ*B≤ε:=by linarith only[bill]
  refine ⟨γ,fee,?_⟩
  filter_upwards [eventually_ge_atTop G₀] with G ge
  have gp':0<G:=gp.trans_le ge
  have fine':(b-1/4)/(G:ℝ)≤γ:=(div_le_div_of_nonneg_left (by linarith only[bl]) (Nat.cast_pos.mpr gp) (by exact_mod_cast ge)).trans fine
  refine ⟨gp',fine',?_⟩
  filter_upwards [win] with k win
  obtain ⟨big,gg,wd,we,near,hu⟩:=win
  rw [abs_div,abs_of_pos rp] at hu
  have slope:3*γ*|u k|≤3*r/4:=by
    have H:=hu
    rw [←mul_div_assoc] at H
    exact ((div_le_iff₀ rp).mp H).trans_eq (by ring)
  exact ⟨big,gg,wd,we,near,slope⟩
#print axioms cofinal_wall_precision
end KiwiLean.R007.BlockFourier.MacroBridge


