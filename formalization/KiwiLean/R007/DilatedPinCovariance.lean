import KiwiLean.R007.InnovationPositive
/-! Quantitative open positive-definiteness around the genuine two-dimensional joint covariance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real Matrix KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace Topology Matrix

theorem dilate_pair {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (1-A*Aᵀ).PosDef) : ∃ c : ℝ, 1 < c ∧ (joint (c • A)).PosDef := by
  let G := fun c : ℝ => (1:Matrix (Fin 2) (Fin 2) ℝ)-(c • A)*(c • A)ᵀ
  have g : G 1 = 1-A*Aᵀ := by simp [G]
  have cont (i j : Fin 2) : Continuous (fun c => G c i j) := by
    simp only [G,Matrix.sub_apply,Matrix.transpose_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two]
    fun_prop
  have ht := (cont 0 0).add (cont 1 1)
  have hc := ((cont 0 0).mul (cont 1 1)).sub ((cont 0 1).mul (cont 1 0))
  have hs : ∀ c, G c 1 0 = G c 0 1 := by
    intro c
    simp [G,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,mul_comm]
  have tr : 0 < G 1 0 0 + G 1 1 1 := by rw [g];exact add_pos h.diag_pos h.diag_pos
  have det : 0 < G 1 0 0 * G 1 1 1-G 1 0 1*G 1 1 0 := by
    simpa only [← Matrix.det_fin_two,g] using h.det_pos
  have et : ∀ᶠ c in 𝓝 (1:ℝ), 0 < G c 0 0 + G c 1 1 := ht.continuousAt.eventually (gt_mem_nhds tr)
  have ed : ∀ᶠ c in 𝓝 (1:ℝ), 0 < G c 0 0*G c 1 1 - G c 0 1*G c 1 0 :=
    hc.continuousAt.eventually (gt_mem_nhds det)
  obtain ⟨c,hc',Ht,Hd⟩ := (et.and ed).exists_gt
  refine ⟨c,hc',joint_posDef ?_⟩
  have E : G c = !![G c 0 0,G c 0 1;G c 0 1,G c 1 1] := by
    ext i j;fin_cases i <;> fin_cases j <;> first | rfl | exact hs c
  change (G c).PosDef
  rw [E]
  apply symm_two_pos Ht
  simpa only [pow_two,hs c] using Hd

#print axioms dilate_pair
end KiwiLean.R007.Gaussian
