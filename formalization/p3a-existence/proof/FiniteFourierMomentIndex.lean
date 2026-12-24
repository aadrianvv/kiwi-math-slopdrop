import FiniteFourierMoments

namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators Classical

noncomputable def finiteFourierValue {ν : Type*} [Fintype ν]
    (f : ν→ℤ) (a : ν→ℂ) (t : AddCircle (1:ℝ)) : ℂ :=
  ∑ n,a n * fourier (f n) t

theorem finite_fourier_moment_on_index {ν ι : Type*} [Fintype ν] [Fintype ι]
    (f : ν→ℤ) (a : ν→ℂ) (m : ℕ) (hm : Fintype.card ι=m) :
    ∫ t : AddCircle (1:ℝ), (finiteFourierValue f a t)^m ∂haarAddCircle =
      ∑ j : ι→ν, if (∑ i,f (j i))=0 then ∏ i,a (j i) else 0 := by
  classical
  let e : (Fin m)≃ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hm])
  let E : (Fin m→ν)≃(ι→ν) := Equiv.arrowCongr e (Equiv.refl ν)
  rw [←E.sum_comp]
  simp_rw [finiteFourierValue,Fintype.sum_pow,Finset.prod_mul_distrib,prod_circle_characters]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul,integral_circle_character]
    have hs : ∑ i,f (E j i) = ∑ i,f (j i) :=
      Fintype.sum_equiv e.symm _ _ (fun i => rfl)
    have hp : ∏ i,a (E j i) = ∏ i,a (j i) :=
      Fintype.prod_equiv e.symm _ _ (fun i => rfl)
    rw [hs,hp]
    split <;> simp
  · intro j _
    exact (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem finiteFourierValue_conj_eq {ν : Type*} [Fintype ν] (f : ν→ℤ) (a : ν→ℂ)
    (s : ν≃ν) (hs : ∀ i,f (s i)=-f i) (ha : ∀ i,a (s i)=star (a i))
    (t : AddCircle (1:ℝ)) :
    star (finiteFourierValue f a t)=finiteFourierValue f a t := by
  unfold finiteFourierValue
  change (starRingEnd ℂ) (∑ n,a n * fourier (f n) t)=_
  rw [map_sum]
  apply Fintype.sum_equiv s
  intro i
  rw [map_mul,ha,hs,fourier_neg]
  rfl

theorem finiteFourierValue_eq_real_re {ν : Type*} [Fintype ν] (f : ν→ℤ) (a : ν→ℂ)
    (s : ν≃ν) (hs : ∀ i,f (s i)=-f i) (ha : ∀ i,a (s i)=star (a i))
    (t : AddCircle (1:ℝ)) :
    (((finiteFourierValue f a t).re:ℝ):ℂ)=finiteFourierValue f a t := by
  have H := congrArg Complex.im (finiteFourierValue_conj_eq f a s hs ha t)
  change -(finiteFourierValue f a t).im=(finiteFourierValue f a t).im at H
  apply Complex.ext
  · rfl
  · change 0=(finiteFourierValue f a t).im
    linarith only [H]

#print axioms finite_fourier_moment_on_index
end KiwiLean.P3a
