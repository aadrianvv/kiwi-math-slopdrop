import PolydiscSeries
namespace KiwiLean.P3a
open scoped BigOperators

noncomputable def polyDiscTerm {σ : Type*} [Fintype σ] (F : MvPowerSeries σ ℤ)
    (z : σ→ℂ) (a : σ→₀ℕ) : ℂ :=
  ((MvPowerSeries.coeff a F:ℤ):ℂ)*∏ i,z i^a i

noncomputable def polyDiscValue {σ : Type*} [Fintype σ] (F : MvPowerSeries σ ℤ)
    (z : σ→ℂ) : ℂ := ∑' a, polyDiscTerm F z a

theorem polyDiscValue_add {σ : Type*} [Fintype σ] (F G : MvPowerSeries σ ℤ)
    (z : σ→ℂ) (hF : Summable (fun a => ‖polyDiscTerm F z a‖))
    (hG : Summable (fun a => ‖polyDiscTerm G z a‖)) :
    Summable (fun a => ‖polyDiscTerm (F+G) z a‖) ∧
      polyDiscValue (F+G) z = polyDiscValue F z + polyDiscValue G z := by
  have H (a : σ→₀ℕ) : polyDiscTerm (F+G) z a = polyDiscTerm F z a+polyDiscTerm G z a := by
    simp only [polyDiscTerm,map_add,Int.cast_add,add_mul]
  refine ⟨?_,?_⟩
  · simp_rw [H]
    exact (hF.add hG).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
  · unfold polyDiscValue
    simp_rw [H]
    exact hF.of_norm.tsum_add hG.of_norm

theorem polyDiscValue_monomial_mul {σ : Type*} [Fintype σ] (F : MvPowerSeries σ ℤ)
    (z : σ→ℂ) (u : σ→₀ℕ) (c : ℤ)
    (hF : Summable (fun a => ‖polyDiscTerm F z a‖)) :
    Summable (fun a => ‖polyDiscTerm (MvPowerSeries.monomial u c*F) z a‖) ∧
      polyDiscValue (MvPowerSeries.monomial u c*F) z =
        ((c:ℂ)*∏ i,z i^u i)*polyDiscValue F z := by
  classical
  let m (a : σ→₀ℕ) := a+u
  have hm : Function.Injective m := fun _ _ h => add_right_cancel h
  let T (a : σ→₀ℕ) := polyDiscTerm (MvPowerSeries.monomial u c*F) z a
  let C := (c:ℂ)*∏ i,z i^u i
  have h0 (a : σ→₀ℕ) (ha : a∉Set.range m) : T a=0 := by
    have hu : ¬u≤a := fun h => ha ⟨a-u,tsub_add_cancel_of_le h⟩
    rw [show T a = polyDiscTerm (MvPowerSeries.monomial u c*F) z a from rfl,polyDiscTerm,
      MvPowerSeries.coeff_monomial_mul,ite_eq_right hu,Int.cast_zero,zero_mul]
  have hT (a : σ→₀ℕ) : T (m a) = C*polyDiscTerm F z a := by
    dsimp only [T,m,C,polyDiscTerm]
    rw [MvPowerSeries.coeff_monomial_mul,ite_eq_left le_add_self,add_tsub_cancel_right,Int.cast_mul]
    simp only [Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]
    ring
  have hh : Summable ((fun a => ‖T a‖) ∘ m) := by
    rw [show ((fun a => ‖T a‖) ∘ m) = (fun a => ‖C*polyDiscTerm F z a‖) from
      funext (fun a => congrArg norm (hT a))]
    simpa only [norm_mul] using hF.mul_left ‖C‖
  refine ⟨(hm.summable_iff (fun a ha => by change ‖T a‖=0; rw [h0 a ha,norm_zero])).mp hh,?_⟩
  have H : HasSum (T ∘ m) (C*polyDiscValue F z) := by
    rw [show T ∘ m = _ from funext hT]
    exact hF.of_norm.hasSum.mul_left C
  exact ((hm.hasSum_iff h0).mp H).tsum_eq

theorem polyDiscValue_poly_mul {σ : Type*} [Fintype σ] (F : MvPowerSeries σ ℤ)
    (P : MvPolynomial σ ℤ) (z : σ→ℂ)
    (hF : Summable (fun a => ‖polyDiscTerm F z a‖)) :
    Summable (fun a => ‖polyDiscTerm ((P : MvPowerSeries σ ℤ)*F) z a‖) ∧
      polyDiscValue ((P : MvPowerSeries σ ℤ)*F) z =
        MvPolynomial.eval₂ (algebraMap ℤ ℂ) z P * polyDiscValue F z := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [MvPolynomial.coe_monomial,MvPolynomial.eval₂_monomial]
    have H := polyDiscValue_monomial_mul F z a c hF
    refine ⟨H.1,H.2.trans ?_⟩
    rw [Finsupp.prod_of_support_subset (s:=Finset.univ) _ (Finset.subset_univ _) _ (fun i _ => pow_zero (z i))]
    rfl
  | add P Q hp hq =>
    rw [MvPolynomial.coe_add,add_mul,MvPolynomial.eval₂_add,add_mul]
    obtain ⟨h₁,h₂⟩ := polyDiscValue_add _ _ z hp.1 hq.1
    exact ⟨h₁,by rw [h₂,hp.2,hq.2]⟩

theorem polyDiscValue_poly {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℤ) (z : σ→ℂ) :
    polyDiscValue (P : MvPowerSeries σ ℤ) z = MvPolynomial.eval₂ (algebraMap ℤ ℂ) z P := by
  classical
  have h0 (a : σ→₀ℕ) (ha : a≠0) : polyDiscTerm (1 : MvPowerSeries σ ℤ) z a=0 := by
    simp [polyDiscTerm,MvPowerSeries.coeff_one,ha]
  have hsum : Summable (fun a => ‖polyDiscTerm (1 : MvPowerSeries σ ℤ) z a‖) := by
    apply summable_of_ne_finset_zero (s:={0})
    intro a ha
    rw [h0 a (by simpa only [Finset.mem_singleton] using ha),norm_zero]
  have h1 : polyDiscValue (1 : MvPowerSeries σ ℤ) z=1 := by
    rw [polyDiscValue,tsum_eq_single 0 h0]
    simp [polyDiscTerm,MvPowerSeries.coeff_zero_one]
  simpa only [mul_one,h1] using (polyDiscValue_poly_mul 1 P z hsum).2

/-- Exact polynomial identity at every point of the polydisc. This
does not use a formal evaluation homomorphism in a non-adic topology. -/
theorem bounded_MvSeries_polydisc_identity {σ : Type*} [Fintype σ]
    (P Q : MvPolynomial σ ℤ) (F : MvPowerSeries σ ℤ) (M : ℝ)
    (hM : ∀ a, ‖((MvPowerSeries.coeff a F:ℤ):ℂ)‖≤M)
    (h : (P : MvPowerSeries σ ℤ)*F=Q)
    (z : σ→ℂ) (hz : ∀ i,‖z i‖<1) :
    MvPolynomial.eval₂ (algebraMap ℤ ℂ) z P * polyDiscValue F z =
      MvPolynomial.eval₂ (algebraMap ℤ ℂ) z Q := by
  have H := (polyDiscValue_poly_mul F P z (bounded_MvSeries_polydisc_summable F M hM z hz)).2
  rw [h,polyDiscValue_poly] at H
  exact H.symm

#print axioms bounded_MvSeries_polydisc_identity
#print axioms polyDiscValue_poly_mul
end KiwiLean.P3a
