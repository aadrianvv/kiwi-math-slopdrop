import FiniteGradeOrthantSum
import StableBlockAverage

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

noncomputable def latticeCoeff {σ : Type*} [Fintype σ] (F : MvPowerSeries σ ℤ)
    (x : σ→ℕ) : ℤ := coeff (Finsupp.equivFunOnFinite.symm x) F

theorem polynomialOrthantTail_as_sum {σ : Type*}
    (P : MvPolynomial σ ℤ) (x : σ→ℕ) :
    polynomialOrthantTail x P = ∑ a∈P.support.filter (fun a : σ→₀ℕ => x≤(⇑a)),P.coeff a := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  simp only [map_sum,polynomialOrthantTail_monomial,Finset.sum_filter]

theorem orthantGradeSum_eq_filter {σ : Type*} [Fintype σ]
    [DecidableRel (α := σ→ℕ) (·≤·)] (F : (σ→ℕ)→ℤ) (x : σ→ℕ) (T : ℕ) :
    orthantGradeSum F x T = ∑ a∈(latticeGradeBall T).filter (fun a => x≤a),F a := by
  unfold orthantGradeSum
  exact Finset.sum_congr (Finset.ext (fun a => by simp only [Finset.mem_filter])) (fun _ _ => rfl)

theorem orthantGradeSum_polynomial {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℤ) (x : σ→ℕ) (T : ℕ)
    (hT : ∀ a∈P.support,latticeGrade (⇑a)≤T) :
    orthantGradeSum (latticeCoeff (P:MvPowerSeries σ ℤ)) x T=polynomialOrthantTail x P := by
  classical
  rw [orthantGradeSum_eq_filter,polynomialOrthantTail_as_sum]
  let I := P.support.filter (fun a : σ→₀ℕ => x≤(⇑a))
  let J := (latticeGradeBall T).filter (fun a => x≤a)
  let K := J.filter (fun a => Finsupp.equivFunOnFinite.symm a∈P.support)
  have he : (∑ a∈J,latticeCoeff (P:MvPowerSeries σ ℤ) a)=
      ∑ a∈K,latticeCoeff (P:MvPowerSeries σ ℤ) a := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hK
    have H : Finsupp.equivFunOnFinite.symm a∉P.support := fun H => hK (Finset.mem_filter.mpr ⟨ha,H⟩)
    exact MvPolynomial.notMem_support_iff.mp H
  trans ∑ a∈J,latticeCoeff (P:MvPowerSeries σ ℤ) a
  · exact Finset.sum_congr (Finset.ext (fun a => by simp only [J,Finset.mem_filter])) (fun _ _ => rfl)
  symm
  trans ∑ a∈I,P.coeff a
  · exact Finset.sum_congr (Finset.ext (fun a => by simp only [I,Finset.mem_filter])) (fun _ _ => rfl)
  symm
  rw [he]
  refine Finset.sum_bij (fun a _ => Finsupp.equivFunOnFinite.symm a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hJ,hS⟩ := Finset.mem_filter.mp ha
    have H : (⇑(Finsupp.equivFunOnFinite.symm a))=a := Finsupp.equivFunOnFinite.apply_symm_apply a
    refine Finset.mem_filter.mpr ⟨hS,?_⟩
    rw [H]
    exact (Finset.mem_filter.mp hJ).2
  · intro a _ b _ he
    exact Finsupp.equivFunOnFinite.symm.injective he
  · intro a ha
    obtain ⟨hS,hx⟩ := Finset.mem_filter.mp ha
    have H : Finsupp.equivFunOnFinite.symm (⇑a)=a := Finsupp.equivFunOnFinite.symm_apply_apply a
    exact ⟨⇑a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(mem_latticeGradeBall _ _).mpr (hT a hS),hx⟩,H.symm ▸ hS⟩,H⟩
  · intro a _
    rfl

theorem orthantGradeAverage_polynomial {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℤ) (x : σ→ℕ) (p : ℕ) :
    StableBlockAverage p (orthantGradeSum (latticeCoeff (P:MvPowerSeries σ ℤ)) x)
      (polynomialOrthantTail x P:ℚ) := by
  apply (StableBlockAverage.const p _).of_eventually_eq
  refine ⟨∑ a∈P.support,latticeGrade (⇑a),fun T hT => ?_⟩
  apply orthantGradeSum_polynomial
  intro a ha
  exact (Finset.single_le_sum (fun (j : σ→₀ℕ) _ => Nat.zero_le (latticeGrade (⇑j))) ha).trans hT

#print axioms orthantGradeAverage_polynomial
end KiwiLean.P3a
