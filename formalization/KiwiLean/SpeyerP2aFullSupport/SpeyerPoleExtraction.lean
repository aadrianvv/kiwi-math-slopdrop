module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerCoefficientArithmetic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

theorem valid_character_infinite {I : Type*} [Finite I] (a : I → ℝ) :
    {h : ℝ | h ≠ 0 ∧ ∀ i, 1-h*a i ≠ 0}.Infinite := by
  let B : Set ℝ := insert 0 (Set.range fun i => (a i)⁻¹)
  have fB : B.Finite := (Set.finite_range _).insert _
  apply ((Set.infinite_univ : (Set.univ : Set ℝ).Infinite).sdiff fB).mono
  intro h hh
  have nh : h ∉ B := hh.2
  refine ⟨fun z => nh (z ▸ Set.mem_insert _ _), ?_⟩
  intro i hi
  have m : h * a i = 1 := by linarith
  have nz : a i ≠ 0 := by intro z; simp [z] at m
  have e : h = (a i)⁻¹ := by
    apply (eq_div_iff nz).2 at m
    simpa [one_div] using m
  exact nh (Set.mem_insert_of_mem _ ⟨i,e.symm⟩)

theorem extract_pole_coefficient {S I : Type*} [Fintype S] (a : S → I → ℝ)
    (w : S → Finset I) (c : S → ℝ) (g : ℝ)
    (V : Set ℝ) (hV : V.Infinite)
    (he : ∀ h ∈ V, h*g = ∑ s, c s * ∏ i∈w s, (1-h*a s i)) :
    g = -(∑ s, c s * ∑ i∈w s, a s i) := by
  let P : ℝ[X] := ∑ s, C (c s) * ∏ i∈w s, (1+C (-a s i)*X)
  have eqP : X*C g = P := by
    apply eq_of_infinite_eval_eq
    apply hV.mono
    intro h hh
    simpa [P,eval_finsetSum,eval_prod,mul_comm h,sub_eq_add_neg,neg_mul,mul_comm h] using he h hh
  have ec := congrArg (fun Q : ℝ[X] => Q.coeff 1) eqP
  change (X*C g).coeff 1 = (∑ s, C (c s) * ∏ i∈w s, (1+C (-a s i)*X)).coeff 1 at ec
  simp only [coeff_X_mul, coeff_C_zero, finsetSum_coeff, coeff_C_mul,
    prod_one_CX_coeff_one,Finset.sum_neg_distrib,mul_neg,Finset.sum_neg_distrib] at ec
  exact ec

#print axioms extract_pole_coefficient
end KiwiLean.Speyer.Structure
