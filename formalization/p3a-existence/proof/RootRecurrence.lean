import PowerZeroOrder
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Div
namespace KiwiLean.P3a
open scoped BigOperators
open Filter

theorem analyticOrderAt_eq_rootMultiplicity (Q : Polynomial ℂ) (hQ : Q≠0) (a : ℂ) :
    analyticOrderAt (fun z=>Q.eval z) a = (Polynomial.rootMultiplicity a Q : ℕ∞) := by
  obtain ⟨G,he,hn⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ a
  have H (P : Polynomial ℂ) : AnalyticAt ℂ (fun z=>P.eval z) a :=
    (AnalyticOnNhd.eval_polynomial P) a (Set.mem_univ _)
  apply (H Q).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun z=>G.eval z,H G,?_,Filter.Eventually.of_forall (fun z=>?_ )⟩
  · exact fun hz=>hn (Polynomial.dvd_iff_isRoot.mpr hz)
  · conv_lhs => rw [he,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C]
    rfl

theorem weighted_product_root_recurrence {ι : Type*} [Fintype ι] {w : ι→ℕ}
    (hw : ∀ i,0<w i) (A : Set ℕ) (N C : ℕ) (hc : 0<C) (h : ∀ n≥N,repCount w A n=C) :
    ∃ Q : Polynomial ℤ, Q.eval 1=(C:ℤ) ∧
      ∀ a : ℂ, ‖a‖<1 → a≠0 →
        (Polynomial.rootMultiplicity a (Q.map (Int.castRingHom ℂ)) : ℕ∞) =
          ∑ i,analyticOrderAt (evalAbsSeries (characteristicSeries A)) (a^(w i)) := by
  obtain ⟨Q,hQ,hP⟩ := exact_weighted_analytic_product hw A N C h
  refine ⟨Q,hQ,fun a ha han=>?_⟩
  have R : Q.map (Int.castRingHom ℂ)≠0 := by
    refine (Polynomial.map_ne_zero_iff (f:=Int.castRingHom ℂ) Int.cast_injective).mpr ?_
    intro z
    rw [z,Polynomial.eval_zero] at hQ
    exact hc.ne' (by exact_mod_cast hQ.symm)
  rw [←analyticOrderAt_eq_rootMultiplicity _ R]
  simpa only [Polynomial.eval_map] using weighted_product_orders hw A hP a ha han

#print axioms weighted_product_root_recurrence
end KiwiLean.P3a
