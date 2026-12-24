import KiwiLean.R552.DisjointSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Set

/-! # Matching polynomial of a graph partitioned into fibres

The fibres may be different graphs and on different numbers of vertices.
The hypothesis is literally that no edge goes between distinct fibres.
-/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators Polynomial
noncomputable section
namespace KiwiLean.R552

universe u

variable {V : Type u} [Finite V]

def inducedPolynomial (G : SimpleGraph V) (U : Set V) : ℕ[X] :=
  @matchingPolynomial U (Fintype.ofFinite U) (G.induce U)

private def splitIso (G : SimpleGraph V) (U : Set V) [DecidablePred (· ∈ U)]
    (hU : ∀ ⦃x y⦄, G.Adj x y → (x ∈ U ↔ y ∈ U)) :
    (G.induce U) ⊕g (G.induce Uᶜ) ≃g G where
  toEquiv := Equiv.Set.sumCompl U
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · rfl
    · rw [Equiv.Set.sumCompl_apply_inl,Equiv.Set.sumCompl_apply_inr]
      exact iff_of_false (fun he => y.2 ((hU he).mp x.2)) (SimpleGraph.not_adj_sum_inl_inr _ _)
    · rw [Equiv.Set.sumCompl_apply_inr,Equiv.Set.sumCompl_apply_inl]
      exact iff_of_false (fun he => x.2 ((hU he).mpr y.2))
        (fun h => SimpleGraph.not_adj_sum_inl_inr _ _ h.symm)
    · rfl

theorem matchingPolynomial_split [Fintype V] (G : SimpleGraph V) (U : Set V)
    (hU : ∀ ⦃x y⦄, G.Adj x y → (x ∈ U ↔ y ∈ U)) :
    matchingPolynomial G = inducedPolynomial G U * inducedPolynomial G Uᶜ := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let : Fintype (↑(Uᶜ : Set V)) := Fintype.ofFinite _
  rw [← matchingPolynomial_iso (splitIso G U hU),matchingPolynomial_sum]
  rfl

omit [Finite V] in
private theorem matchingPolynomial_empty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    matchingPolynomial G = 1 := by
  simp [matchingPolynomial,Polynomial.monomial_zero_left]

private def fibreIso {q : ℕ} (G : SimpleGraph V) (f : V → Fin (q+1)) (i : Fin q)
    (U : Set V) (hU : U = {v | f v = 0})
    (g : (↑(Uᶜ : Set V)) → Fin q) (hg : ∀ x, (g x).succ = f x.1) :
    (G.induce Uᶜ).induce {x | g x = i} ≃g G.induce {x | f x = i.succ} where
  toFun x := ⟨x.1.1, (hg x.1).symm.trans (congrArg Fin.succ x.2)⟩
  invFun x := by
    have hx : x.1 ∉ U := by
      rw [hU]
      change f x.1 ≠ 0
      rw [show f x.1 = i.succ from x.2]
      exact Fin.succ_ne_zero _
    exact ⟨⟨x.1,hx⟩, Fin.succ_injective _ ((hg _).trans x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem matchingPolynomial_fibres (q : ℕ) {V : Type u} [Fintype V]
    (G : SimpleGraph V) (f : V → Fin q)
    (hf : ∀ ⦃x y⦄, G.Adj x y → f x = f y) :
    matchingPolynomial G = ∏ i : Fin q, inducedPolynomial G {v | f v = i} := by
  induction q generalizing V with
  | zero =>
    let : IsEmpty V := ⟨fun x => Fin.elim0 (f x)⟩
    rw [matchingPolynomial_empty]
    simp
  | succ q ih =>
    classical
    let U : Set V := {v | f v = 0}
    let g : (↑(Uᶜ : Set V)) → Fin q := fun x => (f x.1).pred x.2
    have hg (x : (↑(Uᶜ : Set V))) : (g x).succ = f x.1 := Fin.succ_pred _ x.2
    let : Fintype (↑(Uᶜ : Set V)) := Fintype.ofFinite _
    have hg' : ∀ ⦃x y : (↑(Uᶜ : Set V))⦄, (G.induce Uᶜ).Adj x y → g x = g y := by
      intro x y he
      apply Fin.succ_injective q
      rw [hg,hg]
      exact hf (show G.Adj x.1 y.1 from he)
    rw [matchingPolynomial_split G U (fun {x y} h => by change f x = 0 ↔ f y = 0; rw [hf h]),
      Fin.prod_univ_succ]
    have hcomp : inducedPolynomial G Uᶜ =
        ∏ i : Fin q, inducedPolynomial (G.induce Uᶜ) {x | g x = i} :=
      ih (G.induce Uᶜ) g hg'
    rw [hcomp]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold inducedPolynomial
    exact @matchingPolynomial_iso _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) _ _
      (fibreIso G f i U rfl g hg)

end KiwiLean.R552
