import KiwiLean.Nill.Wave1_1ConeNumerator
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Prod

open Set
open scoped Pointwise
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

theorem homogenized_vertices_independent (v : I → E) (hv : AffineIndependent ℝ v) :
    LinearIndependent ℝ (fun i => (v i,(1 : ℝ))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have h₁ := congrArg (LinearMap.fst ℝ E ℝ) hw
  have h₂ := congrArg (LinearMap.snd ℝ E ℝ) hw
  simp only [map_sum,map_smul,LinearMap.fst_apply,LinearMap.snd_apply,map_zero,smul_eq_mul,mul_one] at h₁ h₂
  exact hv.eq_zero_of_sum_eq_zero h₂ h₁ i (Finset.mem_univ _)

theorem convexHull_fintype_weights (v : I → E) {x : E} :
    x ∈ convexHull ℝ (range v) ↔ ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨S,w,h₀,h₁,hx⟩
    let u (i : I) := if i ∈ S then w i else 0
    have hu : ∀ i, 0 ≤ u i := by intro i; by_cases h : i ∈ S <;> simp [u,h,h₀]
    have hu1 : ∑ i, u i = 1 := by
      simp only [u,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact h₁
    have hux : ∑ i, u i • v i = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ h₁] at hx
      simp only [u,ite_smul,zero_smul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact hx
    exact ⟨u,hu,hu1,hux⟩
  · rintro ⟨w,h₀,h₁,hx⟩
    exact mem_convexHull_of_exists_fintype w v h₀ h₁ (fun i => ⟨i,rfl⟩) hx

/-- At every natural height, including zero, the homogenized simplex cone
slice projects to the corresponding dilation of the actual simplex. -/
theorem homogenized_slice_eq_dilate [Nonempty I] (v : I → E)
    (B : Module.Basis I ℝ (E × ℝ)) (hB : ∀ i, B i = (v i,1))
    (n : ℕ) (x : E) :
    (∀ i, 0 ≤ B.repr (x,n) i) ↔ x ∈ (n:ℝ) • convexHull ℝ (range v) := by
  classical
  have hs (w : I → ℝ) :
      ∑ i, w i • B i = ((∑ i, w i • v i), ∑ i, w i) := by
    ext <;> simp [hB,Prod.fst_sum,Prod.snd_sum]
  let c (i : I) := B.repr (x,n) i
  have hb : (∑ i, c i • v i, ∑ i, c i) = (x,(n:ℝ)) := (hs c).symm.trans (B.sum_repr _)
  have hc1 : ∑ i, c i = (n:ℝ) := congrArg Prod.snd hb
  have hcx : ∑ i, c i • v i = x := congrArg Prod.fst hb
  constructor
  · intro hc
    change ∀ i, 0 ≤ c i at hc
    by_cases hn : n = 0
    · subst n
      have hc' : ∀ i, c i = 0 :=
        fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp
          (by simpa using hc1) i (Finset.mem_univ _)
      have hx0 : x = 0 := by simpa [hc'] using hcx.symm
      rw [hx0]
      obtain ⟨i⟩ := (inferInstance : Nonempty I)
      exact ⟨v i,subset_convexHull ℝ _ ⟨i,rfl⟩,by simp⟩
    · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      let w (i : I) := (n:ℝ)⁻¹ * c i
      have hw1 : ∑ i, w i = 1 := by dsimp [w]; rw [← Finset.mul_sum,hc1,inv_mul_cancel₀ hn']
      have hw0 (i : I) : 0 ≤ w i := mul_nonneg (by positivity) (hc i)
      refine ⟨∑ i, w i • v i,(convexHull_fintype_weights v).mpr ⟨w,hw0,hw1,rfl⟩,?_⟩
      change (n:ℝ) • (∑ i, w i • v i) = x
      rw [Finset.smul_sum,← hcx]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul,show (n:ℝ) * w i = c i by dsimp [w]; rw [← mul_assoc,mul_inv_cancel₀ hn',one_mul]]
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,hw,h1,hx⟩ := (convexHull_fintype_weights v).mp hy
    let u (i : I) := (n:ℝ) * w i
    have he : ∑ i, u i • B i = (((n:ℝ) • y),(n:ℝ)) := by
      rw [hs]
      congr 1
      · rw [← hx,Finset.smul_sum]
        simp only [u,smul_smul]
      · dsimp [u]; rw [← Finset.mul_sum,h1,mul_one]
    intro i
    rw [← he]
    have hc : B.repr (∑ j, u j • B j) i = u i := by
      simp [map_sum,Finsupp.finsetSum_apply,smul_eq_mul,Finsupp.single_apply]
    rw [hc]
    exact mul_nonneg (by positivity) (hw i)

#print axioms homogenized_vertices_independent
#print axioms homogenized_slice_eq_dilate
end KiwiLean.Wave1_1
