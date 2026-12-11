import KiwiLean.PermutationCompression.Wave42_6Frobenius
import KiwiLean.PermutationCompression.Wave42_6SparseLower

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "E" => EuclideanSpace ℝ α

omit [DecidableEq α] in
theorem centered_sum_zero {V : Submodule ℝ E} (hV : V≤(ℝ ∙ (onesVector : E))ᗮ) (v : V) :
    ∑ i : α,(v : E) i = 0 := by
  have H := (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜:=ℝ)
    (u:=(onesVector : E)) (v:=(v:E))).mp (hV v.prop)
  simpa [PiLp.inner_apply,Real.inner_apply,onesVector] using H

omit [DecidableEq α] in
theorem unit_sum_sq {V : Submodule ℝ E} (v : V) (hv : ‖v‖=1) :
    ∑ i : α,((v:E) i)^2 = 1 := by
  change ‖(v:E)‖=1 at hv
  simpa [Real.norm_eq_abs,sq_abs,hv] using (EuclideanSpace.norm_sq_eq (v:E)).symm

theorem mean_norm_sq_le {V : Submodule ℝ E} (hV : V≤(ℝ ∙ (onesVector : E))ᗮ)
    (hd : 2 ≤ Fintype.card α) :
    permMean (fun σ => ‖compression V σ‖^2) ≤
      (Module.finrank ℝ V : ℝ)^2 / ((Fintype.card α : ℝ)-1) := by
  let b := stdOrthonormalBasis ℝ V
  have H := permMean_mono (fun σ : Equiv.Perm α => norm_sq_le_fSq b (compression V σ))
  refine H.trans_eq ?_
  have Eentry (σ : Equiv.Perm α) (i j : Fin (Module.finrank ℝ V)) :
    ⟪b i,compression V σ (b j)⟫ =
      ∑ k : α, ((b i : V):E) (σ k)*((b j : V):E) k := by
    rw [real_inner_comm,compression_inner,permCoord_inner_sum]
  simp_rw [fSq_eq_entries,Eentry]
  rw [permMean_finset_sum]
  simp_rw [permMean_finset_sum]
  have C (i j : Fin (Module.finrank ℝ V)) :
      permMean (fun σ => (∑ k : α, ((b i : V):E) (σ k)*((b j : V):E) k)^2) =
        1/((Fintype.card α : ℝ)-1) :=
    permMean_correlation_sq _ _ (centered_sum_zero hV (b i)) (centered_sum_zero hV (b j))
      (unit_sum_sq _ (b.norm_eq_one i)) (unit_sum_sq _ (b.norm_eq_one j)) hd
  simp_rw [C]
  simp [pow_two,div_eq_mul_inv,mul_assoc]

theorem permMean_sq_le (f : Equiv.Perm α → ℝ) :
    (permMean f)^2 ≤ permMean (fun p => (f p)^2) := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.univ : Finset (Equiv.Perm α)) f 1
  simp only [Pi.one_apply,mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have h : (0 : ℝ) < Fintype.card (Equiv.Perm α) := by positivity
  unfold permMean
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) h).mpr
  nlinarith [mul_le_mul_of_nonneg_right H h.le]

theorem mean_norm_upper {V : Submodule ℝ E} (hV : V≤(ℝ ∙ (onesVector : E))ᗮ)
    (hd : 2 ≤ Fintype.card α) :
    permMean (fun σ => ‖compression V σ‖) ≤
      min 1 ((Module.finrank ℝ V : ℝ) / Real.sqrt ((Fintype.card α : ℝ)-1)) := by
  apply le_min
  · have H := permMean_mono (f:=fun p => ‖compression V p‖) (g:=fun _ => 1) (fun p : Equiv.Perm α => by
      rw [← compressionSize_eq_norm]
      exact compressionSize_le_one V p)
    have HOne : permMean (fun _ : Equiv.Perm α => 1)=1 := by
      unfold permMean
      simp [ne_of_gt (show (0:ℝ)<Fintype.card (Equiv.Perm α) by positivity)]
    exact H.trans_eq HOne
  · have H := (permMean_sq_le (fun p : Equiv.Perm α => ‖compression V p‖)).trans (mean_norm_sq_le hV hd)
    have hD : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
    have Hsqrt : (0 : ℝ)≤(Fintype.card α : ℝ)-1 := by linarith
    have R : ((Module.finrank ℝ V : ℝ)/Real.sqrt ((Fintype.card α : ℝ)-1))^2 =
        (Module.finrank ℝ V : ℝ)^2/((Fintype.card α : ℝ)-1) := by
      rw [div_pow,Real.sq_sqrt Hsqrt]
    rw [← R] at H
    exact le_of_sq_le_sq H (by positivity)

#print axioms mean_norm_upper
end KiwiLean.Wave42_6
