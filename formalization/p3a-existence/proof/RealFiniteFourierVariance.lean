import RealFiniteFourierMoments

namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators Classical

theorem finite_fourier_even_two_eq_mass {ν : Type*} [Fintype ν]
    (f : ν→ℤ) (hf : Function.Injective f) (a : ν→ℂ)
    (s : ν≃ν) (hs : ∀ i,f (s i)=-f i) (ha : ∀ i,a (s i)=star (a i)) :
    ∫ t : AddCircle (1:ℝ), |(finiteFourierValue f a t).re|^2 ∂haarAddCircle =
      ∑ i,‖a i‖^2 := by
  classical
  let _ : DecidableEq (Fin 2) := Classical.decEq _
  have H := real_fourier_even_moment_eq_coeff_sum (ι:=Fin 2) f a 1 (by simp) s hs ha
  norm_num only [mul_one] at H
  rw [H,zeroSumWords,Finset.sum_filter]
  have H' :
      (∑ j : Fin 2→ν, if (∑ i,(f (j i):ℚ))=0 then (∏ i,a (j i)).re else 0) =
      ∑ p : ν×ν, if (f p.1:ℚ)+f p.2=0 then (a p.1*a p.2).re else 0 := by
    apply Fintype.sum_equiv (finTwoArrowEquiv ν)
    intro w
    rw [Fin.sum_univ_two,Fin.prod_univ_two]
    rfl
  rw [H',Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have HH (j : ν) : (f i:ℚ)+(f j:ℚ)=0 ↔ j=s i := by
    constructor
    · intro h
      apply hf
      rw [hs]
      exact_mod_cast (show (f j:ℚ)=-(f i:ℚ) by linarith only [h])
    · rintro rfl
      rw [hs,Int.cast_neg,add_neg_cancel]
  simp_rw [HH]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,ite_true,ha]
  change ((a i)*(starRingEnd ℂ) (a i)).re=_
  rw [Complex.mul_conj,Complex.sq_norm,Complex.ofReal_re]

#print axioms finite_fourier_even_two_eq_mass
end KiwiLean.P3a
