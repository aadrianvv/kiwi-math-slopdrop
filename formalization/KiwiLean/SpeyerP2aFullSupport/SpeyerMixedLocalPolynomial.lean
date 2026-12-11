module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedQuotientSign

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial
variable {E : Type*}

noncomputable def plusQuotientPoly {I : Type*} [Fintype I] (B : I → Bool) (x : I → ℝ) : ℝ[X] :=
  ∏ i, if B i then 1 else X + C (x i)

theorem plusQuotientPoly_eval {I : Type*} [Fintype I] (B : I → Bool) (x : I → ℝ) (t : ℝ) :
    (plusQuotientPoly B x).eval t = quotientProduct B (fun i => x i+t) := by
  change evalRingHom t (plusQuotientPoly B x) = _
  rw [plusQuotientPoly,map_prod,quotientProduct]
  apply Finset.prod_congr rfl
  intro i _
  cases B i <;> simp [add_comm]

noncomputable def localQPolyBy {n : ℕ} (M : Matroid E) (f : Fin (n+1) → E) (z : Fin (n+1) → ℝ) : ℝ[X] :=
  ∑ s : FixedOrder (n+1), C ((adjacentDenom (List.ofFn (z ∘ s)))⁻¹) *
    plusQuotientPoly (fun i : Fin (n+1) => rankJump M (List.ofFn (f ∘ s)) i.val) (z ∘ s)

theorem localQPolyBy_eval {n : ℕ} (M : Matroid E) (f : Fin (n+1) → E) (z : Fin (n+1) → ℝ) (t : ℝ) :
    (localQPolyBy M f z).eval t = localQBy M f (fun i => z i+t) := by
  change evalRingHom t (localQPolyBy M f z) = _
  rw [localQPolyBy,map_sum,localQBy]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul, coe_evalRingHom,eval_C,plusQuotientPoly_eval,localLinear_at_zero,
    adjacentDenom_ofFn,adjacentDenom_ofFn]
  have E (a b : ℝ) : a+t-(b+t)=a-b := by ring
  simp only [Function.comp_apply,E]
  rw [div_eq_mul_inv,mul_comm]
  rfl

theorem localQPolyBy_constant {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (hf : Function.Injective f) (hF : range f = M.E) (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    localQPolyBy M f z = C (if M.eRank=1 ∧ (∀ i, M.IsNonloop (f i)) then 1 else 0) := by
  apply Polynomial.funext
  intro t
  rw [localQPolyBy_eval,eval_C]
  exact localQBy_full M f hf hF _ (fun _ _ h => hz (add_right_cancel h))

#print axioms localQPolyBy_constant
end KiwiLean.Speyer.Structure.Cells
