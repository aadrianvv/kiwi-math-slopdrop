module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRawLinear
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedRefinementProduct

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical
variable {E : Type*}

theorem basisFactor_at_zero {I : Type*} [Fintype I] (B : I → Bool) (x : I → ℝ) :
    (basisFactor B x).coeff 0=1 := by
  rw [coeff_zero_eq_eval_zero]
  change evalRingHom (0:ℝ) (basisFactor B x) = 1
  rw [basisFactor,map_prod]
  exact Finset.prod_eq_one (fun i _ => by cases B i <;> simp)

theorem localLinear_at_zero {n : ℕ} (M : Matroid E) (L : List E) (z : Fin (n+1) → ℝ) :
    localLinear M L z 0 =
      quotientProduct (fun (i : Fin (n+1)) => rankJump M L i.val) z / adjacentDenom (List.ofFn z) := by
  simp [localLinear,linearNumerator,basisFactor_at_zero]

noncomputable def localQBy {n : ℕ} (M : Matroid E) (f : Fin (n+1) → E) (z : Fin (n+1) → ℝ) : ℝ :=
  ∑ s : FixedOrder (n+1), localLinear M (List.ofFn (f ∘ s)) (z ∘ s) 0

theorem localQBy_reorder {n : ℕ} (M : Matroid E) (f : Fin (n+1) → E) (z : Fin (n+1) → ℝ)
    (p : FixedOrder (n+1)) : localQBy M (f ∘ p) (z ∘ p) = localQBy M f z :=
  Equiv.sum_comp (Equiv.mulLeft p) (fun s : FixedOrder (n+1) => localLinear M (List.ofFn (f ∘ s)) (z ∘ s) 0)

theorem localQBy_special {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (hf : Function.Injective f) (z : Fin (n+2) → ℝ) (hz : Function.Injective z)
    (i : Fin (n+2)) (c : Bool) (hc : if c then M.IsColoop (f i) else M.IsLoop (f i)) :
    localQBy M f z = 0 := by
  let p : FixedOrder (n+2) := Equiv.swap 0 i
  rw [←localQBy_reorder M f z p]
  exact actual_global_linear_special M n (f ∘ p) (hf.comp p.injective)
    (by simp [p]) c hc (z ∘ p) (hz.comp p.injective) 0

theorem localQBy_delete {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (hf : Function.Injective f) (hF : range f = M.E) (z : Fin (n+2) → ℝ) (hz : Function.Injective z)
    (hN : M.IsNonloop (f 0)) (hC : ¬M.IsColoop (f 0)) :
    localQBy M f z = localQBy (M ＼ {f 0}) (f ∘ Fin.succ) (z ∘ Fin.succ) := by
  have H := actual_global_linear_dc M n f hf hF rfl hN hC z hz 0
  simpa [localQBy,localLowerLinear,previousCoeff,Function.comp_def] using H

#print axioms localQBy_delete
end KiwiLean.Speyer.Structure.Cells
