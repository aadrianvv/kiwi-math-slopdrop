import OrthantMassIdentifiesRadial
import DirectionalTailIntegrality

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem latticeCoeff_monomial_mul {σ : Type*} [Fintype σ]
    (a : σ→₀ℕ) (c : ℤ) (E : MvPowerSeries σ ℤ) (x : σ→ℕ) :
    latticeCoeff (monomial a c*E) x =
      if (⇑a)≤x then c*latticeCoeff E (x-(⇑a)) else 0 := by
  classical
  unfold latticeCoeff
  rw [coeff_monomial_mul]
  have hx : (⇑(Finsupp.equivFunOnFinite.symm x))=x := Finsupp.equivFunOnFinite.apply_symm_apply x
  have h : a≤Finsupp.equivFunOnFinite.symm x ↔ (⇑a)≤x := by
    rw [Finsupp.le_def,←hx]
    rfl
  have he : Finsupp.equivFunOnFinite.symm x-a=Finsupp.equivFunOnFinite.symm (x-(⇑a)) := by
    ext j
    simp [Finsupp.tsub_apply]
  by_cases hh : (⇑a)≤x
  · rw [ite_eq_left hh,ite_eq_left (h.mpr hh),he]
  · rw [ite_eq_right hh,ite_eq_right (fun k => hh (h.mp k))]

theorem orthantGradeSum_scalar {σ : Type*} [Fintype σ] (c : ℤ) (f : (σ→ℕ)→ℤ)
    (x : σ→ℕ) (t : ℕ) :
    orthantGradeSum (fun a => c*f a) x t = c*orthantGradeSum f x t := by
  exact (Finset.mul_sum _ _ _).symm

theorem orthantGradeSum_monomial_mul {σ : Type*} [Fintype σ]
    (a : σ→₀ℕ) (c : ℤ) (E : MvPowerSeries σ ℤ) (x : σ→ℕ) (t : ℕ)
    (ht : latticeGrade (⇑a)≤t) :
    orthantGradeSum (latticeCoeff (monomial a c*E)) x t =
      c*orthantGradeSum (latticeCoeff E) (x-(⇑a)) (t-latticeGrade (⇑a)) := by
  rw [funext (latticeCoeff_monomial_mul a c E),orthantGradeSum_translate (fun y => c*latticeCoeff E y) x (⇑a) t ht,
    orthantGradeSum_scalar]

theorem orthant_mass_polynomial_multiplies {σ : Type*} [Fintype σ]
    (D Q : MvPolynomial σ ℤ) (E : MvPowerSeries σ ℤ)
    (hQ : (D : MvPowerSeries σ ℤ)*E=Q)
    (p : ℕ) (hp : 0<p) (T : (σ→ℕ)→ℚ)
    (hT : ∀ x,StableBlockAverage p (orthantGradeSum (latticeCoeff E) x) (T x)) :
    ∀ x, (∑ a∈D.support,(D.coeff a:ℚ)*T (x-(⇑a)))=(polynomialOrthantTail x Q:ℚ) := by
  classical
  intro x
  let s (a : σ→₀ℕ) (t : ℕ) :=
    D.coeff a*orthantGradeSum (latticeCoeff E) (x-(⇑a)) (t-latticeGrade (⇑a))
  have hs := StableBlockAverage.sum D.support s
    (fun a => (D.coeff a:ℚ)*T (x-(⇑a)))
    (fun a _ => ((hT (x-(⇑a))).shift (latticeGrade (⇑a))).mul_const (D.coeff a))
  have Hg : (Q:MvPowerSeries σ ℤ) = ∑ a∈D.support,monomial a (D.coeff a)*E := by
    rw [←hQ]
    conv_lhs => rw [MvPolynomial.as_sum D]
    change (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial σ ℤ →+* MvPowerSeries σ ℤ) _ * E=_
    rw [map_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => congrArg (·*E) (MvPolynomial.coe_monomial _ _))
  have he : ∃ t₀ : ℕ, ∀ t≥t₀,orthantGradeSum (latticeCoeff (Q:MvPowerSeries σ ℤ)) x t =
      ∑ a∈D.support,s a t := by
    refine ⟨∑ a∈D.support,latticeGrade (⇑a),fun t ht => ?_⟩
    rw [Hg]
    have H : latticeCoeff (∑ a∈D.support,monomial a (D.coeff a)*E) =
        fun y => ∑ a∈D.support,latticeCoeff (monomial a (D.coeff a)*E) y := by
      funext y
      simp only [latticeCoeff,map_sum]
    rw [H,orthantGradeSum_sum]
    apply Finset.sum_congr rfl
    intro a ha
    exact orthantGradeSum_monomial_mul a _ E x t
      ((Finset.single_le_sum (fun (b : σ→₀ℕ) _ => Nat.zero_le (latticeGrade (⇑b))) ha).trans ht)
  exact (hs.of_eventually_eq he).unique hp (orthantGradeAverage_polynomial Q x p)

#print axioms orthant_mass_polynomial_multiplies
end KiwiLean.P3a
