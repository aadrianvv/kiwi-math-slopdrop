import KiwiLean.PermutationCompression.Wave42_6Main

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [Fintype α]
local notation "E" => EuclideanSpace ℝ α

theorem compression_norm_of_shared_unit {V : Submodule ℝ E} (σ : Equiv.Perm α)
    {x y : E} (hx : x∈V) (hy : y∈V) (hxN : ‖x‖=1) (hyN : ‖y‖=1)
    (hxy : permCoord σ y=x) : ‖compression V σ‖=1 := by
  rw [← compressionSize_eq_norm]
  apply le_antisymm (compressionSize_le_one _ _)
  have H := inner_le_compressionSize σ hx hy hxN hyN
  rwa [hxy,real_inner_self_eq_norm_sq,hxN,one_pow,abs_one] at H

theorem compression_norm_of_high_rank {V : Submodule ℝ E}
    (hV : V≤(ℝ ∙ (onesVector : E))ᗮ)
    (hd : Fintype.card α-1 < 2*Module.finrank ℝ V)
    (hα : 0<Fintype.card α) (σ : Equiv.Perm α) :
    ‖compression V σ‖=1 := by
  let W : Submodule ℝ E := (ℝ ∙ (onesVector : E))ᗮ
  let P := (permCoord σ).toLinearEquiv
  let U := V.map P.toLinearMap
  have hUdim : Module.finrank ℝ U=Module.finrank ℝ V := P.finrank_map_eq V
  have hWdim : Module.finrank ℝ W=Fintype.card α-1 := centered_finrank hα
  have hU : U≤W := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    apply (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜:=ℝ)
      (u:=(onesVector : E)) (v:=P y)).mpr
    rw [PiLp.inner_apply]
    have H := Equiv.sum_comp σ.symm (fun i : α => y i)
    simp only [onesVector,PiLp.toLp_apply,Real.inner_apply,one_mul]
    change (∑ i : α, (permCoord σ y) i)=0
    simp_rw [permCoord_apply]
    exact H.trans (centered_sum_zero hV (⟨y,hy⟩ : V))
  have hs : V⊔U≤W := sup_le hV hU
  have hsd := Submodule.finrank_mono hs
  have hdims := Submodule.finrank_sup_add_finrank_inf_eq V U
  have hInf : 0<Module.finrank ℝ (V⊓U : Submodule ℝ E) := by omega
  have hb : (V⊓U : Submodule ℝ E)≠⊥ := by
    intro H
    rw [H,finrank_bot] at hInf
    omega
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨y,hy,hxy⟩ := Submodule.mem_map.mp hx.2
  have he : permCoord σ y=x := hxy
  have hnorm : ‖y‖ = ‖x‖ := by rw [← he,(permCoord σ).norm_map]
  have hxN : ‖x‖≠0 := norm_ne_zero_iff.mpr hx0
  let c : ℝ := ‖x‖⁻¹
  apply compression_norm_of_shared_unit σ (V.smul_mem c hx.1) (V.smul_mem c hy)
  · simp [c,norm_smul,hxN]
  · simp [c,norm_smul,hnorm,hxN]
  · rw [map_smul,he]

#print axioms compression_norm_of_high_rank
end KiwiLean.Wave42_6
