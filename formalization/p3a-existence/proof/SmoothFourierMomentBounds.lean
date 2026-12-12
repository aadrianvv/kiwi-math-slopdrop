import SUnitBlockReindex
import RealFiniteFourierMoments

namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators Classical

noncomputable def smoothMomentErrorConstant (S : Finset ℕ) (M : ℝ) (q : ℕ) : ℝ :=
  partitionMomentConstant (Fin q⊕Fin q) (smoothMomentK S M)

theorem smooth_bad_word_mass_bound {ν : Type*} [Fintype ν]
    (q : ℕ) (S : Finset ℕ) (f : ν→ℤ) (hf : Function.Injective f)
    (hf₀ : ∀ i,f i≠0) (hfS : ∀ i,(f i).natAbs.primeFactors⊆S)
    (a : ν→ℂ) (M δ : ℝ) (hM : 0≤M)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hA : ∀ i,‖a i‖≤δ) (hMass : ∑ i,‖a i‖^2≤M) :
    (∑ x∈signedBadWords (ι:=Fin q⊕Fin q) (fun n => (f n:ℚ)),∏ i,‖a (x i)‖) ≤
      δ*smoothMomentErrorConstant S M q :=
  finite_bad_word_mass_bound (fun n => (f n:ℚ)) (fun n => Int.cast_ne_zero.mpr (hf₀ n))
    (fun n => ‖a n‖) (fun _ => norm_nonneg _) (smoothMomentK S M)
    (fun n => by unfold smoothMomentK; positivity) δ hδ hδ1
    (fun C => smooth_minimal_block_uniform_bound C S f hf hf₀ hfS _ (fun _ => norm_nonneg _)
      M δ hM hδ hδ1 hA hMass)

theorem smooth_fourier_even_moment_upper {ν : Type*} [Fintype ν]
    (q : ℕ) (S : Finset ℕ) (f : ν→ℤ) (hf : Function.Injective f)
    (hf₀ : ∀ i,f i≠0) (hfS : ∀ i,(f i).natAbs.primeFactors⊆S)
    (a : ν→ℂ) (s : ν≃ν) (hs : ∀ i,f (s i)=-f i) (ha : ∀ i,a (s i)=star (a i))
    (M δ : ℝ) (hM : 0≤M) (hδ : 0≤δ) (hδ1 : δ≤1) (hA : ∀ i,‖a i‖≤δ) (hMass : ∑ i,‖a i‖^2≤M) :
    ∫ t : AddCircle (1:ℝ), |(finiteFourierValue f a t).re|^(2*q) ∂haarAddCircle ≤
      ((Fintype.card (Finset (Finset (Fin q⊕Fin q))) : ℕ):ℝ)*M^q + δ*smoothMomentErrorConstant S M q := by
  have Hq : Fintype.card (Fin q⊕Fin q)=2*q := by rw [Fintype.card_sum,Fintype.card_fin,two_mul]
  rw [real_fourier_even_moment_eq_coeff_sum f a q Hq s hs ha]
  exact zeroSumWords_abs_upper q Hq s (fun n => (f n:ℚ))
    (fun x y h => hf (by change (f x:ℚ)=(f y:ℚ) at h; exact_mod_cast h))
    (fun i => by rw [hs,Int.cast_neg]) a ha M _ hM hMass
    (smooth_bad_word_mass_bound q S f hf hf₀ hfS a M δ hM hδ hδ1 hA hMass)

theorem smooth_fourier_even_moment_lower {ν : Type*} [Fintype ν] [Nonempty ν]
    (k : ℕ) (S : Finset ℕ) (f : ν→ℤ) (hf : Function.Injective f)
    (hf₀ : ∀ i,f i≠0) (hfS : ∀ i,(f i).natAbs.primeFactors⊆S)
    (a : ν→ℂ) (s : ν≃ν) (hs : ∀ i,f (s i)=-f i) (ha : ∀ i,a (s i)=star (a i))
    (M δ : ℝ) (hM : 0≤M) (hδ : 0≤δ) (hδ1 : δ≤1) (hA : ∀ i,‖a i‖≤δ) (hMass : ∑ i,‖a i‖^2≤M) :
    ((k+2).factorial:ℝ)*((∑ i,‖a i‖^2)^(k+2)-(((k+2:ℕ):ℝ)^2*δ^2)*(∑ i,‖a i‖^2)^(k+1))
        - δ*smoothMomentErrorConstant S M (k+2) ≤
      ∫ t : AddCircle (1:ℝ), |(finiteFourierValue f a t).re|^(2*(k+2)) ∂haarAddCircle := by
  have Hq : Fintype.card (Fin (k+2)⊕Fin (k+2))=2*(k+2) := by
    rw [Fintype.card_sum,Fintype.card_fin,two_mul]
  rw [real_fourier_even_moment_eq_coeff_sum f a _ Hq s hs ha]
  have H := zeroSumWords_cross_lower (k+2) s (fun n => (f n:ℚ))
    (fun x y h => hf (by change (f x:ℚ)=(f y:ℚ) at h; exact_mod_cast h))
    (fun i => by rw [hs,Int.cast_neg]) a ha _
    (smooth_bad_word_mass_bound (k+2) S f hf hf₀ hfS a M δ hM hδ hδ1 hA hMass)
  refine le_trans ?_ H
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact distinct_tuple_product_mass_lower k (fun n => ‖a n‖^2) (δ^2)
    (fun _ => sq_nonneg _) (fun n => pow_le_pow_left₀ (norm_nonneg _) (hA n) _)

#print axioms smooth_fourier_even_moment_upper
#print axioms smooth_fourier_even_moment_lower
end KiwiLean.P3a
