import KiwiLean.PermutationCompression.Wave42_6LargeLower

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
local notation "E" => EuclideanSpace ℝ α

theorem fixed_pair_prob {a b : α} (h : a≠b) :
    permMean (fun σ => if σ a=a ∧ σ b=b then (1:ℝ) else 0) =
      1/((Fintype.card α : ℝ)*((Fintype.card α : ℝ)-1)) := by
  rw [permMean_two_images (fun c d => if c=a ∧ d=b then (1:ℝ) else 0) h]
  have H : (a,b) ∈ (Finset.univ : Finset α).offDiag := by simp [Finset.mem_offDiag,h]
  simp only [← Prod.mk.injEq,Finset.sum_ite_eq',H,ite_true]

theorem compression_one_of_supported_fixed
    {V : Submodule ℝ E} {s : Finset α} {x : E} (hx : x∈V) (hn : ‖x‖=1)
    (hxs : ∀ a∉s, x a=0) (σ : Equiv.Perm α)
    (hσ : ∀ a∈s,σ a=a) :
    ‖compression V σ‖=1 := by
  rw [← compressionSize_eq_norm]
  apply le_antisymm (compressionSize_le_one V σ)
  have heq : permCoord σ x=x := by
    ext a
    rw [permCoord_apply]
    by_cases ha : a∈s
    · have he : σ.symm a=a := σ.symm_apply_eq.mpr (hσ a ha).symm
      rw [he]
    · have hnot : σ.symm a∉s := by
        intro h
        have H := hσ (σ.symm a) h
        rw [σ.apply_symm_apply] at H
        exact ha (H.symm ▸ h)
      rw [hxs _ hnot,hxs _ ha]
  have H := inner_le_compressionSize σ hx hx hn hn
  rw [heq,real_inner_self_eq_norm_sq,hn,one_pow,abs_one] at H
  exact H

theorem bounded_dimension_compression_lower (hd : 2≤Fintype.card α) (hd' : Fintype.card α<64)
    (hp1 : 0<p) (hp : p ≤ Fintype.card α-1) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V=p ∧ V≤(ℝ ∙ (onesVector : E))ᗮ ∧
      (1:ℝ)/4096 ≤ permMean (fun σ => ‖compression V σ‖) := by
  obtain ⟨e⟩ : Nonempty (Fin 1 × Fin 1 × Bool ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hd)
  let U := blockSpace e
  let W : Submodule ℝ E := (ℝ ∙ (onesVector : E))ᗮ
  have hD : Module.finrank ℝ W = Fintype.card α-1 := centered_finrank (by omega)
  have hU : Module.finrank ℝ U=1 := blockSpace_dim e (by decide)
  obtain ⟨V,hUV,hVW,hVV⟩ := exists_dim_extension (W:=W) U (blockSpace_centered e) (p-1) (by omega)
  refine ⟨V,by omega,hVW,?_⟩
  let a := e (0,0,false)
  let b := e (0,0,true)
  have hAB : a≠b := by simp [a,b,e.injective.eq_iff]
  have M (σ : Equiv.Perm α) :
      (if σ a=a ∧ σ b=b then (1:ℝ) else 0) ≤ ‖compression V σ‖ := by
    split_ifs with h
    · have Hσ : ∀ c∈blockSupport e, σ c=c := by
        intro c hc
        obtain ⟨⟨i,j,k⟩,_,rfl⟩ := Finset.mem_map.mp hc
        have hi : i=0 := Subsingleton.elim _ _
        have hj : j=0 := Subsingleton.elim _ _
        subst i j
        cases k
        · exact h.1
        · exact h.2
      have hv : blockVector e 0 ∈ V := hUV (Submodule.subset_span (Set.mem_range_self 0))
      exact (compression_one_of_supported_fixed hv ((blockVector_orthonormal e (by decide)).norm_eq_one 0)
        (fun a ha => blockVector_outside e 0 ha) σ Hσ).ge
    · positivity
  have C := permMean_mono M
  rw [fixed_pair_prob hAB] at C
  have hdR : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
  have hdR' : (Fintype.card α : ℝ) < 64 := by exact_mod_cast hd'
  refine (le_div_iff₀ (by nlinarith)).mpr ?_ |>.trans C
  nlinarith [mul_nonneg (show 0≤(64:ℝ)-Fintype.card α by linarith)
    (show 0≤(64:ℝ)+Fintype.card α by positivity)]

#print axioms bounded_dimension_compression_lower
end KiwiLean.Wave42_6
