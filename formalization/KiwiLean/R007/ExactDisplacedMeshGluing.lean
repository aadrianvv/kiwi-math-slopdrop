import KiwiLean.R007.ExactMeshLiminfGluing
/-! Take the fixed-inner mesh limit first, then send the mesh size
to infinity and the signed wall offset to zero. This statement does
not assume convergence of the sought full-cut price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open Filter Real
open scoped Topology
theorem displaced_mesh_gluing (target:ℕ→ℝ)(cash:ℕ→ℝ→ℕ→ℝ)(limit:ℕ→ℝ→ℝ)(a:ℝ)
    (native:∀m r,Tendsto (cash m r) atTop (𝓝 (limit m r)))
    (center:Tendsto (fun m=>limit m 0) atTop (𝓝 a))
    (lip:∃C:ℝ,0<C ∧ ∀m r,|limit m r-limit m 0|≤C*|r|)
    (fence:∀r:ℝ,0<r→∀e:ℝ,0<e→∀ᶠ m in atTop,∀ᶠ k in atTop,
       cash m r k≤target k+e ∧ target k≤cash m (-r) k+e):
    Tendsto target atTop (𝓝 a):=by
  obtain ⟨C,cp,L⟩:=lip
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let e:=ε/5
  have ee:0<e:=div_pos ep (by norm_num)
  let r:=e/C
  have rp:0<r:=div_pos ee cp
  have cr:C*r=e:=by dsimp only[r];field_simp
  obtain ⟨m,box,near⟩:=((fence r rp e ee).and (Metric.tendsto_nhds.mp center e ee)).exists
  filter_upwards [box,Metric.tendsto_nhds.mp (native m r) e ee,
     Metric.tendsto_nhds.mp (native m (-r)) e ee] with k bk left right
  have lp:=L m r;have lm:=L m (-r)
  rw [abs_of_pos rp,cr] at lp
  rw [abs_neg,abs_of_pos rp,cr] at lm
  rw [Real.dist_eq] at left right near ⊢
  obtain ⟨ll,lr⟩:=abs_le.mp lp;obtain ⟨ml,mr⟩:=abs_le.mp lm
  obtain ⟨nl,nr⟩:=abs_lt.mp near;obtain ⟨xl,xr⟩:=abs_lt.mp left;obtain ⟨yl,yr⟩:=abs_lt.mp right
  apply abs_lt.mpr
  dsimp only[e] at *
  exact ⟨by linarith only[bk.1,ll,nl,xl,ep],by linarith only[bk.2,mr,nr,yr,ep]⟩
#print axioms displaced_mesh_gluing
end KiwiLean.R007.BlockFourier.MacroBridge

