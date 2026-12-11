module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerQuadraticExtraction
public import KiwiLean.SpeyerP2aSupport.SpeyerQuadraticRoots
public import KiwiLean.SpeyerP2aSupport.SpeyerInsertionDenominator

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

theorem orderPrefix_list {n : ℕ} (s : FinOrder n) (k : ℕ) :
    orderPrefixSet s k = {x | x∈(List.ofFn s).take k} := by
  ext x
  change atPos s x < k ↔ x∈(List.ofFn s).take k
  rw [List.mem_take_iff_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn]
  constructor
  · intro H
    exact ⟨atPos s x, lt_min H (s.symm x).isLt, s.apply_symm_apply x⟩
  · rintro ⟨j,hj,H⟩
    have H' := congrArg s.symm H
    rw [s.symm_apply_apply] at H'
    change (s.symm x).val < k
    rw [←H']
    exact (lt_min_iff.mp hj).1

theorem orderFlag_eq_rankJump {n : ℕ} (M : Matroid (Fin n)) (s : FinOrder n) (i : Fin n) :
    orderBasisFlag M s i = rankJump M (List.ofFn s) i.val := by
  unfold orderBasisFlag takes rankJump
  rw [←orderPrefix_succ,←orderPrefix_list,←orderPrefix_list]
  simp only [zRank,Int.ofNat_lt]
  congr 1
  let A := orderPrefixSet s i.val
  let B := orderPrefixSet s (i.val+1)
  have fA := (M.isRkFinite_of_finite (Set.toFinite A)).eRk_lt_top.ne
  have fB := (M.isRkFinite_of_finite (Set.toFinite B)).eRk_lt_top.ne
  have H := @ENat.natCast_lt_natCast (M.eRk A).toNat (M.eRk B).toNat
  rw [ENat.natCast_toNat_eq_self.mpr fA, ENat.natCast_toNat_eq_self.mpr fB] at H
  exact propext H.symm

theorem adjacentDenom_ofFn (n : ℕ) (a : Fin (n+1) → ℝ) :
    adjacentDenom (List.ofFn a) = ∏ k : Fin n, (a k.succ-a k.castSucc) := by
  induction n with
  | zero => simp [List.ofFn_succ, adjacentDenom]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.prod_univ_succ]
    have J : adjacentDenom (a 0 :: List.ofFn (fun i : Fin (n+1) => a i.succ)) =
        (a (Fin.succ (0 : Fin (n+1)))-a 0) * adjacentDenom (List.ofFn (fun i : Fin (n+1) => a i.succ)) := by
      conv_lhs => rw [List.ofFn_succ]
      conv_rhs => rhs; rw [List.ofFn_succ]
      rfl
    rw [J,ih]
    congr 1

theorem quadraticNumerator_order {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2) → ℝ)
    (s : FinOrder (n+2)) :
    quadraticNumerator (orderBasisFlag M s) (a ∘ s) (Fin.last (n+1)) ((orderA M s).card-2) =
       (∏ k∈orderQ M s, a (s k)) *
         (∏ k∈orderA M s, (1+C (-a (s k))*X)).coeff ((orderA M s).card-2) *
         ∑ k∈orderW M s, a (s k) := by
  unfold quadraticNumerator basisFactor quotientProduct quotientTrace
  rw [orderW,orderQ,orderA,Finset.prod_filter,Finset.prod_filter,
    Finset.filter_filter,Finset.sum_filter]
  congr 2
  · apply Finset.prod_congr rfl
    intro k _
    cases orderBasisFlag M s k <;> rfl
  · funext k
    have hl : k.val = n+1 ↔ k = Fin.last (n+1) := ⟨fun h => Fin.ext (by simpa using h), fun h => by simpa using congrArg Fin.val h⟩
    cases orderBasisFlag M s k <;> simp [hl]

theorem classical_normalized_quadratic {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i) (hr : 2≤M.eRank.toNat)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) (a : Fin (n+2) → ℝ)
    (ha : Function.Injective a) :
    -(classicalHPoly M (fun i => (T i : ℝ))).coeff 2 =
      ∑ s : FinOrder (n+2),
        quadraticNumerator (fun k : Fin (n+2) => rankJump M (List.ofFn s) k.val)
          (a ∘ s) (Fin.last (n+1)) (M.eRank.toNat-2) / adjacentDenom (List.ofFn (a ∘ s)) := by
  rw [classicalHPoly_coeff_two M hM hN hC hr T hT a ha, neg_neg]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [←orderFlag_eq_rankJump, ←orderA_card M hM s]
  rw [quadraticNumerator_order, adjacentDenom_ofFn]
  change orderQuadWeight M a s * _ = _ / orderD a s
  rw [orderQuadWeight,div_mul_eq_mul_div]

#print axioms classical_normalized_quadratic
end KiwiLean.Speyer.Structure
