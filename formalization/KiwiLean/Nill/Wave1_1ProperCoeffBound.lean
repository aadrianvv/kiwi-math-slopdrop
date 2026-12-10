import KiwiLean.Nill.Wave1_1OrdinaryCoeffCap
import KiwiLean.Nill.Wave1_1TotalProperBudget

open Set Polynomial
open scoped Polynomial
namespace KiwiLean.Wave1_1
variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite K]

theorem toric_top_polynomial (P : Set E) [Fintype (exposedFaceSet P)] :
    actualDualToricPolynomial P ⟨P,IsExposed.refl _⟩ = 1 := by
  ext j
  rw [actualDualToricPolynomial_coeff]
  unfold actualDualToricCoeff
  rw [KiwiLean.Wave1_1Toric.toricCoeff]
  have hr : dualFaceRank P ⟨P,IsExposed.refl _⟩ = 0 := Nat.sub_self _
  simp [hr,coeff_one]

noncomputable def localProperCoeffConstant (N : ℕ) : ℝ :=
  ((N+1:ℝ) * ordinaryNumeratorConstant N * (1 + ((N:ℝ)+1)*2^N*N)^N) *
    (∑ k ∈ Finset.range N, (2*(N+1)*(N+2):ℝ)^k)

theorem actualLocalEhrhart_proper_coeff_bound {S : Set E} (hS : S.Finite)
    [Fintype (exposedFaceSet (convexHull ℝ S))]
    (A : Module.Basis K ℝ E) (hA : S ⊆ Submodule.span ℤ (range A))
    (N : ℕ) (hN : exposedFaceRank (convexHull ℝ S) ≤ N) :
    0 ≤ localProperCoeffConstant N ∧ ∀ (D : ℝ),
      (let P := convexHull ℝ S
        ∑ G ∈ primalFaceCovers P ⟨P,IsExposed.refl _⟩, actualFaceVolume A hS hA G ≤
          D * actualFaceVolume A hS hA ⟨P,IsExposed.refl _⟩) →
      ∀ j ≤ N,
        |(actualLocalEhrhart A (convexHull ℝ S)).coeff j -
          (ordinaryNumerator A (convexHull ℝ S)).coeff j| ≤
          localProperCoeffConstant N * D * actualFaceVolume A hS hA ⟨convexHull ℝ S,IsExposed.refl _⟩ := by
  classical
  let P := convexHull ℝ S
  let Q : exposedFaceSet P := ⟨P,IsExposed.refl _⟩
  let v := actualFaceVolume A hS hA
  let Cg := (1 + ((N:ℝ)+1)*2^N*N)^N
  let Csum := ∑ k ∈ Finset.range N, (2*(N+1)*(N+2):ℝ)^k
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  let C0 := ordinaryNumeratorConstant N
  obtain ⟨hC0,hC0'⟩ := ordinaryNumerator_uniform_bound hS A hA N hN
  have hC0b : 0 ≤ C0 := zero_le_one.trans hC0
  let C := (N+1:ℝ)*C0*Cg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨mul_nonneg hC (Finset.sum_nonneg fun _ _ => by positivity),?_⟩
  intro D hD j hj
  have hflag := actual_flag_volume_proper_sum hS A hA N hN D hD
  have hg (F : exposedFaceSet P) (k : ℕ) :
      |(actualDualToricPolynomial P F).coeff k| ≤ Cg * actualFlagCount P F := by
    rw [actualDualToricPolynomial_coeff]
    apply (actualDualToricCoeff_le_flag_count hS F k).trans
    have hr : dualFaceRank P F ≤ N := (Nat.sub_le ..).trans hN
    have h' : 1 ≤ 1 + ((exposedFaceRank P:ℝ)+1)*2^exposedFaceRank P*exposedFaceRank P := by
      exact le_add_of_nonneg_right (by positivity)
    apply mul_le_mul_of_nonneg_right _ (actualFlagCount_nonneg _ _)
    have Hb : 1 + ((exposedFaceRank P:ℝ)+1)*2^exposedFaceRank P*exposedFaceRank P ≤
        1 + ((N:ℝ)+1)*2^N*N := by gcongr; norm_num
    exact (pow_le_pow_left₀ (by linarith) Hb _).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hr)
  let term (F : exposedFaceSet P) :=
    (-1 : ℝ[X])^(dualFaceRank P F) * ordinaryNumerator A F * actualDualToricPolynomial P F
  have hterm (F : exposedFaceSet P) :
      |(term F).coeff j| ≤ C * (actualFlagCount P F * v F) := by
    have hc : (-1 : ℝ[X]) ^ dualFaceRank P F = Polynomial.C ((-1 : ℝ) ^ dualFaceRank P F) := by
      rw [map_pow,map_neg,map_one]
    have hv : 0 ≤ v F := actualFaceVolume_nonneg A hS hA F
    have hw : 0 ≤ actualFlagCount P F := actualFlagCount_nonneg P F
    unfold term
    rw [hc,mul_assoc,coeff_C_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,coeff_mul]
    calc
      _ ≤ ∑ p ∈ Finset.antidiagonal j,
          |(ordinaryNumerator A F).coeff p.1 * (actualDualToricPolynomial P F).coeff p.2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ Finset.antidiagonal j, (C0*v F)*(Cg*actualFlagCount P F) := by
        apply Finset.sum_le_sum
        intro p _
        rw [abs_mul]
        exact mul_le_mul (hC0' F p.1) (hg F p.2) (abs_nonneg _) (mul_nonneg hC0b hv)
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.Nat.card_antidiagonal,Nat.cast_add,Nat.cast_one]
        have hh : (j:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast (Nat.succ_le_succ hj)
        have H := mul_le_mul_of_nonneg_right hh (show 0 ≤ (C0*v F)*(Cg*actualFlagCount P F) by positivity)
        dsimp [C]
        nlinarith
  have hq : (term Q).coeff j = (ordinaryNumerator A P).coeff j := by
    unfold term
    have hr : dualFaceRank P Q = 0 := Nat.sub_self _
    rw [hr,pow_zero,one_mul,toric_top_polynomial,mul_one]
  have he : (Finset.univ : Finset (exposedFaceSet P)).erase Q =
      Finset.univ.filter (fun F => 0 < dualFaceRank P F) := by
    ext F
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_filter,true_and]
    constructor
    · intro h
      have H := exposedFaceRank_strict F.property Q.property
        (ssubset_iff_subset_ne.mpr ⟨F.property.subset,fun he => h (Subtype.ext he)⟩)
      change exposedFaceRank (F:Set E) < exposedFaceRank P at H
      unfold dualFaceRank
      omega
    · rintro h he
      rw [he] at h
      change 0 < exposedFaceRank P - exposedFaceRank P at h
      omega
  change |(∑ F, term F).coeff j - (ordinaryNumerator A P).coeff j| ≤ _
  rw [finsetSum_coeff,← Finset.sum_erase_add _ _ (Finset.mem_univ Q),hq,add_sub_cancel_right,he]
  calc
    _ ≤ ∑ F ∈ Finset.univ.filter (fun F => 0 < dualFaceRank P F), |(term F).coeff j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ F ∈ Finset.univ.filter (fun F => 0 < dualFaceRank P F), C*(actualFlagCount P F*v F) :=
      Finset.sum_le_sum (fun F _ => hterm F)
    _ = C * ∑ F ∈ Finset.univ.filter (fun F => 0 < dualFaceRank P F), actualFlagCount P F*v F :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := by
      change _ ≤ (C*Csum)*D*v Q
      simpa only [Csum,mul_assoc] using mul_le_mul_of_nonneg_left hflag hC

#print axioms actualLocalEhrhart_proper_coeff_bound
end KiwiLean.Wave1_1
