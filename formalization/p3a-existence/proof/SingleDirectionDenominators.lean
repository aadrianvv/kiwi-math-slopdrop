import SingleMassDirection
import HomogeneousFactorGrade

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem collinear_support_of_directional_dvd {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (W P : MvPolynomial σ ℤ)
    (hW : MvPolynomial.constantCoeff W≠0)
    (hdiv : P∣W) (hP : MvPolynomial.constantCoeff P≠0)
    (h : ∀ a ∈ W.support, ∃ k : ℕ, a=k • u)
    (a : σ→₀ℕ) (ha : a∈P.support) (i j : σ) : u i * a j = u j * a i := by
  classical
  let w (k : σ) : ℤ := (if k=j then (u i:ℤ) else 0) - (if k=i then (u j:ℤ) else 0)
  have he (v : σ→₀ℕ) : signedSplineDegree w v = (u i:ℤ)*v j-(u j:ℤ)*v i := by
    unfold signedSplineDegree w
    simp_rw [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h0 (a : σ→₀ℕ) (ha : a ∈ W.support) : signedSplineDegree w a=0 := by
    obtain ⟨k,rfl⟩ := h a ha
    rw [he]
    simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,Nat.cast_mul]
    ring
  have H := signedGrade_zero_of_homogeneous_dvd w W h0 P hP hdiv hW a ha
  rw [he,sub_eq_zero] at H
  exact_mod_cast H

theorem weight_polynomial_has_direction {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (w k : ι→ℕ) (u : S→₀ℕ)
    (hk : ∀ i, valuationMonomial S (w i)=k i • u) :
    ∀ a ∈ (weightMvPolynomial S w).support, ∃ j : ℕ, a=j • u := by
  classical
  intro a ha
  by_contra! h
  have H := MvPolynomial.mem_support_iff.mp ha
  apply H
  simp only [weightMvPolynomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,hk]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (Ne.symm (h _))

theorem weight_polynomial_nonzero_constant {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (w k : ι→ℕ) (u : S→₀ℕ)
    (hk : ∀ i, valuationMonomial S (w i)=k i • u) (h0 : ∃ i,k i=0) :
    MvPolynomial.constantCoeff (weightMvPolynomial S w)≠0 := by
  classical
  obtain ⟨j,hj⟩ := h0
  rw [MvPolynomial.constantCoeff_eq]
  simp only [weightMvPolynomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,hk]
  apply ne_of_gt
  refine Finset.sum_pos' (fun i _ => by split <;> norm_num) ⟨j,Finset.mem_univ _,?_⟩
  simp [hj]

theorem directional_denominator_eq_one_of_distinct {σ : Type*} [Fintype σ]
    (u v : σ→₀ℕ) (hne : u≠v)
    (hu : u≠0) (hgu : Finset.univ.gcd (fun i => u i)=1)
    (hv : v≠0) (hgv : Finset.univ.gcd (fun i => v i)=1)
    (m : ℕ) (hm : 0<m) (W D : MvPolynomial σ ℤ)
    (hW : MvPolynomial.constantCoeff W≠0)
    (hw : ∀ a ∈ W.support, ∃ k : ℕ, a=k • u)
    (hd : D ∣ W) (hvD : D ∣ rayGeometricPoly v m)
    (hEval : MvPolynomial.eval (fun _ => (1:ℤ)) D=1) :
    D=1 := by
  classical
  have hbin : D∣rayBinomial (m • v) := by
    rw [rayBinomial_factor_geometric]
    exact hvD.trans (dvd_mul_right _ _)
  have hmn : m • v≠0 := by
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hv
    intro h
    have H := DFunLike.congr_fun h i
    exact (Nat.mul_ne_zero hm.ne' (Finsupp.mem_support_iff.mp hi)) (by
      simpa [Finsupp.smul_apply] using H)
  have hC : MvPolynomial.constantCoeff D ≠ 0 := by
    apply IsUnit.ne_zero
    apply isUnit_of_dvd_one
    have H := map_dvd MvPolynomial.constantCoeff hbin
    simpa [rayBinomial, MvPolynomial.constantCoeff_monomial,hv,hm.ne'] using H
  obtain ⟨i,j,hij⟩ := primitive_directions_ne_nonparallel u v hu hgu hgv hne
  have hSupp (a : σ→₀ℕ) (ha : a ∈ D.support) : a=0 := by
    obtain ⟨k,hk⟩ := primitive_direction_binomial_divisor_support v hv hgv m hm D hbin a ha
    have H := collinear_support_of_directional_dvd u W D hW hd hC hw a ha i j
    rw [hk] at H
    simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] at H
    by_cases h : k=0
    · simp [hk,h]
    · have h' : (u i*v j)*k=(u j*v i)*k := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using H
      exact False.elim (hij (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h) h'))
  have hD : D=MvPolynomial.C (MvPolynomial.constantCoeff D) := by
    ext a
    by_cases ha : a=0
    · subst a
      rw [MvPolynomial.coeff_C]; simp [MvPolynomial.constantCoeff_eq]
    · have H := MvPolynomial.notMem_support_iff.mp (fun h => ha (hSupp a h))
      rw [H,MvPolynomial.coeff_C]
      simp [Ne.symm ha]
  rw [hD] at hEval
  rw [MvPolynomial.eval_C] at hEval
  rw [hD,hEval,map_one]

#print axioms directional_denominator_eq_one_of_distinct
end KiwiLean.P3a
