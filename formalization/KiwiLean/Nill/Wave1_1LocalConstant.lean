import KiwiLean.Nill.Wave1_1LocalPolynomial

open Set Polynomial
open scoped PowerSeries Polynomial
namespace KiwiLean.Wave1_1

private theorem neg_one_pow_sub_real {a b : ℕ} (h : b ≤ a) :
    (-1 : ℝ)^(a-b) = (-1 : ℝ)^a * (-1 : ℝ)^b := by
  have he : (-1 : ℝ)^b * (-1 : ℝ)^b = 1 := by
    rw [← pow_add,show b+b = 2*b by omega,pow_mul]
    norm_num
  calc
    _ = (-1 : ℝ) ^ (a-b) * ((-1 : ℝ)^b * (-1 : ℝ)^b) := by rw [he,mul_one]
    _ = _ := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h]

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

theorem actual_face_alternating_sum (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (hn : (halfspacePolytope l b).Nonempty)
    [Fintype (exposedFaceSet (halfspacePolytope l b))] :
    ∑ F : exposedFaceSet (halfspacePolytope l b), (-1 : ℝ)^(dualFaceRank _ F) = 0 := by
  classical
  let P := halfspacePolytope l b
  let F := exposedFaceSet P
  let B : F := ⟨∅,isExposed_empty⟩
  let T : Finset F := Finset.univ.erase B
  let W : F → ℝ := fun G => (-1)^dualFaceRank P G
  let d := exposedFaceRank P
  have hn' : P.Nonempty := hn
  have hd : 0 < d := by simp [d,exposedFaceRank,hn']
  have hB : W B = (-1:ℝ)^d := by simp [W,B,dualFaceRank,d,exposedFaceRank]
  have hBE : (∅ : Set E) ⊂ P :=
    ssubset_iff_exists.mpr ⟨empty_subset _,hn.choose,hn.choose_spec,notMem_empty _⟩
  have HE := polytope_face_interval_euler l b hbounded (IsExposed.refl P) isExposed_empty hBE
  simp only [exposedFaceRank_empty,Nat.sub_zero] at HE
  let U := intervalAbove P (∅ : Set E)
  let e : T ≃ U :=
    { toFun := fun G => ⟨G.val.val,G.val.property,ssubset_iff_subset_ne.mpr
          ⟨empty_subset _,fun he => (Finset.mem_erase.mp G.property).1
            (Subtype.ext he.symm)⟩⟩
      invFun := fun G => ⟨⟨G.val,G.property.1⟩,Finset.mem_erase.mpr
          ⟨fun he => (ssubset_iff_subset_ne.mp G.property.2).2
            (congrArg (fun a : F => a.val) he).symm,Finset.mem_univ _⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype U := Fintype.ofEquiv T e
  rw [finsum_eq_sum_of_fintype,← Fintype.sum_equiv e
    (fun x : T => sweepWeight (exposedFaceRank x.val.val - 1))
    (fun x : U => sweepWeight (exposedFaceRank x.val - 1)) (fun _ => rfl)] at HE
  have HE' := congrArg (fun z : ℤ => (z:ℝ)) HE
  push_cast at HE'
  have hW (G : T) : W G.val =
      (-1 : ℝ)^(d-1) * (sweepWeight (exposedFaceRank G.val.val-1) : ℝ) := by
    have hnG : (G.val : Set E).Nonempty := by
      by_contra! H
      exact (Finset.mem_erase.mp G.property).1 (Subtype.ext H)
    have hG : 0 < exposedFaceRank G.val.val := by simp [exposedFaceRank,hnG]
    have hlo := (exposedFaceRank_le_top G.val.property)
    change exposedFaceRank G.val.val ≤ d at hlo
    change (-1 : ℝ)^(d-exposedFaceRank G.val.val) =
      (-1 : ℝ)^(d-1) * (sweepWeight (exposedFaceRank G.val.val-1) : ℝ)
    have H : d-exposedFaceRank G.val.val = (d-1)-(exposedFaceRank G.val.val-1) := by omega
    rw [H,neg_one_pow_sub_real (by omega)]
    norm_num [sweepWeight]
  have hsum : ∑ G ∈ T, W G = (-1 : ℝ)^(d-1) := by
    rw [← Finset.sum_attach]
    change (∑ G : T, W G.val) = _
    simp_rw [hW]
    rw [← Finset.mul_sum,HE',mul_one]
  change (∑ G : F, W G) = 0
  rw [← Finset.sum_erase_add Finset.univ W (Finset.mem_univ B)]
  change (∑ G ∈ T, W G) + W B = 0
  rw [hsum,hB]
  have H := pow_succ (-1 : ℝ) (d-1)
  rw [show d-1+1 = d by omega] at H
  linarith

theorem actualLocalEhrhart_coeff_zero (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (hn : (halfspacePolytope l b).Nonempty)
    [Fintype (exposedFaceSet (halfspacePolytope l b))] (A : Module.Basis K ℝ E) :
    (actualLocalEhrhart A (halfspacePolytope l b)).coeff 0 = 0 := by
  rw [← Polynomial.constantCoeff_apply,actualLocalEhrhart,map_sum]
  simp only [map_mul,map_pow,map_neg,map_one,Polynomial.constantCoeff_apply,ordinaryNumerator_coeff_zero,
    actualDualToricPolynomial_coeff,actualDualToricCoeff_zero l b hbounded,mul_one]
  exact actual_face_alternating_sum l b hbounded hn

#print axioms actual_face_alternating_sum
#print axioms actualLocalEhrhart_coeff_zero
end KiwiLean.Wave1_1
