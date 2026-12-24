module

public import KiwiLean.SpeyerP2bcSupport.P2bActualBraidPair
public import KiwiLean.SpeyerP2bcSupport.P2bTropicalRefinementAssembly
public import KiwiLean.SpeyerP2bcSupport.P2bChamberCharacter

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {n : ℕ}

theorem normalList_eval {I : Type*} [Fintype I] (T : Fin (n+1) → ℝˣ)
    (a : I → RootArrow (Fin (n+1))) :
    evaluatedDenom (latticeCoordinateEval T) (normalList a) =
      ∏ i, (1-(T (a i).head : ℝ)/(T (a i).tail : ℝ)) := by
  unfold evaluatedDenom chamberDenom normalList
  rw [List.map_map,Finset.prod_map_toList,map_prod]
  simp only [Function.comp_apply,map_sub,map_one,latticeCoordinateEval_arrow]

theorem descending_normalList_eval (T : Fin (n+1) → ℝˣ) (s : FinOrder (n+1)) :
    evaluatedDenom (latticeCoordinateEval T) (normalList (descendingArrow s)) =
      ratioPathDenom (List.ofFn (fun i => (T (s i) : ℝ))) := by
  rw [normalList_eval,ratioPathDenom_ofFn]
  rfl

theorem descending_active_eval (T : Fin (n+1) → ℝˣ)
    (s t : FinOrder (n+1)) (d x : RealZeroSum n) :
    evaluatedDenom (latticeCoordinateEval T)
      (normalList (fun i : active (pairRows s t) (pairLevels t d) x => descendingPairArrow s t i)) =
      tiedRatioDenom s x (fun i => T i) * tiedRatioDenom t (x-d) (fun i=>T i) := by
  rw [normalList_eval,← (activeSumChart s t d x).prod_comp,Fintype.prod_sum_type]
  unfold tiedRatioDenom
  rfl

theorem descending_normalList_eval_nonzero (T : Fin (n+1) → ℝˣ)
    (hT : Function.Injective T) (s : FinOrder (n+1)) :
    evaluatedDenom (latticeCoordinateEval T) (normalList (descendingArrow s)) ≠ 0 := by
  rw [normalList_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change 1-(T (s i.succ) : ℝ)/(T (s i.castSucc) : ℝ) ≠ 0
  exact ratio_nonzero_of_distinct _ _ (Units.ne_zero _)
    (fun h => Fin.castSucc_lt_succ.ne (s.injective (hT (Units.ext h))))

theorem boxed_descending_pair_scalar (T : Fin (n+1) → ℝˣ) (hT : Function.Injective T)
    (s t : FinOrder (n+1)) (d : RealZeroSum n) {X : Type*} [Fintype X]
    (p : X → RealZeroSum n) (w : X → ℤ)
    (nonempty : ∃ z, refinesPoint s z ∧ refinesPoint t (z-d))
    (hp : ∀ x, refinesPoint s (p x) ∧ refinesPoint t (p x-d))
    (leaf : ∀ z, refinesPoint s z ∧ refinesPoint t (z-d) →
      LeafPivot (fun i : active (pairRows s t) (pairLevels t d) z =>
        (descendingPairArrow s t i).coords))
    (mass : ∀ J : Finset (Fin n ⊕ Fin n),
      (∃ z, (refinesPoint s z ∧ refinesPoint t (z-d)) ∧
        J ⊆ active (pairRows s t) (pairLevels t d) z) →
      (∑ x, if J ⊆ active (pairRows s t) (pairLevels t d) (p x) then w x else 0) = 1) :
    (∑ x, (w x : ℝ) / (tiedRatioDenom s (p x) (fun i=>T i) *
      tiedRatioDenom t (p x-d) (fun i=>T i))) =
      if s=t then 1/ratioPathDenom (List.ofFn (fun i => (T (s i) : ℝ))) else 0 := by
  let a := descendingPairArrow s t
  let φ := latticeCoordinateEval T
  let F (x : X) := rootChamberFace a
    (active (pairRows s t) (pairLevels t d) (p x)) (leaf _ (hp x)) (w x)
  let A := normalList (descendingArrow s)
  let B := normalList (descendingArrow t)
  have perm (x : X) : (A++B).Perm ((F x).inactive++(F x).active) :=
    (normalList_sum_elim_perm (descendingArrow s) (descendingArrow t)).symm.trans
      (normalList_subsets_perm a _)
  have eq := boxed_descending_pair_polynomial s t d p w nonempty hp leaf mass
  have E := scalar_chamber_pair φ A B F perm
    (descending_normalList_eval_nonzero T hT s) (descending_normalList_eval_nonzero T hT t)
    _ eq
  have lhs (x : X) : evaluatedDenom φ (F x).active =
      tiedRatioDenom s (p x) (fun i=>T i) * tiedRatioDenom t (p x-d) (fun i=>T i) :=
    descending_active_eval T s t d (p x)
  have lhs' :
      (∑ x, ((F x).weight:ℝ) / evaluatedDenom φ (F x).active) =
      ∑ x, (w x : ℝ)/(tiedRatioDenom s (p x) (fun i=>T i)*tiedRatioDenom t (p x-d) (fun i=>T i)) := by
    exact Finset.sum_congr rfl (fun x _=>by rw [lhs]; rfl)
  rw [← lhs',E]
  by_cases h : s=t
  · subst t
    rw [ite_eq_left rfl,ite_eq_left rfl]
    change evaluatedDenom φ A / (evaluatedDenom φ A*evaluatedDenom φ A) = _
    rw [← descending_normalList_eval T s]
    simpa only [one_mul] using mul_div_mul_right (1:ℝ) (evaluatedDenom φ A) (descending_normalList_eval_nonzero T hT s)
  · rw [ite_eq_right h,ite_eq_right h,map_zero,zero_div]

#print axioms descending_active_eval
#print axioms descending_normalList_eval_nonzero
#print axioms boxed_descending_pair_scalar
end KiwiLean.Speyer.Structure.Cells
