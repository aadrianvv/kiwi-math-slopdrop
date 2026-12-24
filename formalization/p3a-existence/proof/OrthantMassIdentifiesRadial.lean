import PolynomialGradeMass
import ClippedLatticeInjective

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem latticeCoeff_weight_mul {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (w : ι→ℕ) (E : MvPowerSeries S ℤ) (x : S→ℕ) :
    latticeCoeff ((weightMvPolynomial S w : MvPowerSeries S ℤ)*E) x =
      ∑ i, if valuationVector S (w i)≤x then latticeCoeff E (x-valuationVector S (w i)) else 0 := by
  classical
  unfold weightMvPolynomial latticeCoeff
  change coeff (Finsupp.equivFunOnFinite.symm x)
    ((MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial S ℤ →+* MvPowerSeries S ℤ) _ * E)=_
  rw [map_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial S ℤ →+* MvPowerSeries S ℤ)
    (MvPolynomial.monomial (valuationMonomial S (w i)) 1)=monomial (valuationMonomial S (w i)) 1
      from MvPolynomial.coe_monomial _ _,coeff_monomial_mul,one_mul]
  have h : valuationMonomial S (w i)≤Finsupp.equivFunOnFinite.symm x ↔ valuationVector S (w i)≤x := by
    rw [Finsupp.le_def]
    have H : (⇑(Finsupp.equivFunOnFinite.symm x))=x := Finsupp.equivFunOnFinite.apply_symm_apply x
    simp only [valuationMonomial_apply,show ∀ j : S,(Finsupp.equivFunOnFinite.symm x) j=x j from congrFun H]
    rfl
  have he : Finsupp.equivFunOnFinite.symm x-valuationMonomial S (w i) =
      Finsupp.equivFunOnFinite.symm (x-valuationVector S (w i)) := by
    ext j
    simp [Finsupp.tsub_apply]
  by_cases hh : valuationVector S (w i)≤x
  · rw [ite_eq_left hh,ite_eq_left (h.mpr hh),he]
  · rw [ite_eq_right hh,ite_eq_right (fun k => hh (h.mp k))]

theorem orthant_mass_solves_clipped_equation {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (w : ι→ℕ) (E : MvPowerSeries S ℤ) (Q : MvPolynomial S ℤ)
    (hQ : (weightMvPolynomial S w : MvPowerSeries S ℤ)*E=Q)
    (p : ℕ) (hp : 0<p) (T : (S→ℕ)→ℚ)
    (hT : ∀ x,StableBlockAverage p (orthantGradeSum (latticeCoeff E) x) (T x)) :
    ∀ x, (∑ i,T (x-valuationVector S (w i)))=(polynomialOrthantTail x Q:ℚ) := by
  classical
  intro x
  let v (i : ι) := valuationVector S (w i)
  have he (t : ℕ) (ht : ∀ i,latticeGrade (v i)≤t) :
      orthantGradeSum (latticeCoeff (Q:MvPowerSeries S ℤ)) x t =
      ∑ i,orthantGradeSum (latticeCoeff E) (x-v i) (t-latticeGrade (v i)) := by
    rw [←hQ]
    rw [funext (latticeCoeff_weight_mul S w E)]
    rw [orthantGradeSum_sum]
    exact Finset.sum_congr rfl (fun i _ => orthantGradeSum_translate _ _ _ _ (ht i))
  have hale := StableBlockAverage.sum Finset.univ
    (fun i t => orthantGradeSum (latticeCoeff E) (x-v i) (t-latticeGrade (v i))) (fun i => T (x-v i))
    (fun i _ => (hT (x-v i)).shift (latticeGrade (v i)))
  have hevt : ∃ t₀ : ℕ, ∀ t≥t₀,orthantGradeSum (latticeCoeff (Q:MvPowerSeries S ℤ)) x t =
      ∑ i,orthantGradeSum (latticeCoeff E) (x-v i) (t-latticeGrade (v i)) := by
    refine ⟨∑ i,latticeGrade (v i),fun t ht => he t (fun i => ?_)⟩
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (latticeGrade (v j)))
      (Finset.mem_univ i)).trans ht
  exact (hale.of_eventually_eq hevt).unique hp (orthantGradeAverage_polynomial Q x p)

theorem orthant_mass_eq_radial {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Finset ℕ) (w : ι→ℕ) (Q : MvPolynomial S ℤ)
    (f : (S→ℕ)→ℝ) (T : (S→ℕ)→ℚ)
    (hf : ∀ x, (∑ i,f (x-valuationVector S (w i)))=(polynomialOrthantTail x Q:ℝ))
    (hT : ∀ x, (∑ i,T (x-valuationVector S (w i)))=(polynomialOrthantTail x Q:ℚ)) :
    ∀ x,(T x:ℝ)=f x := by
  have H (x : S→ℕ) : (∑ i,((T (x-valuationVector S (w i)) : ℝ)-f (x-valuationVector S (w i)))) = 0 := by
    rw [Finset.sum_sub_distrib,hf]
    rw [←Rat.cast_sum,hT]
    simp
  intro x
  exact sub_eq_zero.mp (clipped_lattice_convolution_injective
    (fun i => valuationVector S (w i)) (fun y => (T y:ℝ)-f y) H x)

#print axioms orthant_mass_solves_clipped_equation
#print axioms orthant_mass_eq_radial
end KiwiLean.P3a
