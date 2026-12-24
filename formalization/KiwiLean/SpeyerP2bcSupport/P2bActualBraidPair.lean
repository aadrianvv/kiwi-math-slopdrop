module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedDiagonal
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedTieKernel
public import KiwiLean.SpeyerP2bcSupport.P2bBraidBranchCones

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {n : ℕ}

def descendingPairArrow (s t : FinOrder (n+1)) : Fin n ⊕ Fin n → RootArrow (Fin (n+1)) :=
  Sum.elim (descendingArrow s) (descendingArrow t)

theorem descendingPairRows (s t : FinOrder (n+1)) (i : Fin n ⊕ Fin n) :
    dotPair (descendingPairArrow s t i).realRoot = -pairRows s t i := by
  cases i with
  | inl i =>
    change dotPair (rootVector (s i.castSucc) (s i.succ)) = -orderRow s i
    rw [dotPair_root]
    ext x; change x.val (s i.succ) - x.val (s i.castSucc) = -(x.val (s i.castSucc)-x.val (s i.succ))
    ring
  | inr i =>
    change dotPair (rootVector (t i.castSucc) (t i.succ)) = -orderRow t i
    rw [dotPair_root]
    ext x; change x.val (t i.succ) - x.val (t i.castSucc) = -(x.val (t i.castSucc)-x.val (t i.succ))
    ring

theorem descendingPair_full (s t : FinOrder (n+1)) :
    ∀ d : RealZeroSum n, (∀ i, dotPair (descendingPairArrow s t i).realRoot d = 0) → d=0 := by
  intro d hd
  apply pairRows_pointed s t
  intro i
  simpa only [descendingPairRows,LinearMap.neg_apply,neg_eq_zero] using hd i

theorem descendingPair_active (s t : FinOrder (n+1)) (d x : RealZeroSum n) :
    activeConstraints (fun i=>dotPair (descendingPairArrow s t i).realRoot) (fun i=> -(pairLevels t d i)) x =
      active (pairRows s t) (pairLevels t d) x := by
  ext i
  rw [mem_activeConstraints]
  simp [descendingPairRows,active]

theorem descendingPair_feasible (s t : FinOrder (n+1)) (d x : RealZeroSum n) :
    HalfspaceFeasible (fun i=>dotPair (descendingPairArrow s t i).realRoot) (fun i=> -(pairLevels t d i)) x ↔
      refinesPoint s x ∧ refinesPoint t (x-d) := by
  constructor
  · intro h
    refine ⟨coords_antitone_of_adjacent s x ?_,coords_antitone_of_adjacent t (x-d) ?_⟩
    · intro i
      have H := h (.inl i)
      simpa [descendingPairRows, pairRows, pairLevels] using H
    · intro i
      have H := h (.inr i)
      have hh : orderRow t i d ≤ orderRow t i x := by
        simpa [descendingPairRows, pairRows, pairLevels] using H
      rw [map_sub]
      exact sub_nonneg.mpr hh
  · rintro ⟨hs,ht⟩ i
    cases i with
    | inl i =>
      have H := hs (Fin.castSucc_lt_succ (i:=i)).le
      simpa [descendingPairRows,pairRows,pairLevels,orderRow,diffRow] using
        (neg_nonpos.mpr (sub_nonneg.mpr H))
    | inr i =>
      have H := ht (Fin.castSucc_lt_succ (i:=i)).le
      change x.val (t i.succ) - d.val (t i.succ) ≤ x.val (t i.castSucc) - d.val (t i.castSucc) at H
      have E : orderRow t i d ≤ orderRow t i x := by
        change d.val (t i.castSucc)-d.val (t i.succ) ≤ x.val (t i.castSucc)-x.val (t i.succ)
        linarith
      simpa [descendingPairRows,pairRows,pairLevels] using (neg_le_neg E)

theorem descendingPair_diagonal_nonempty (s : FinOrder (n+1)) (d : RealZeroSum n) :
    ∃ x, HalfspaceFeasible (fun i=>dotPair (descendingPairArrow s s i).realRoot)
      (fun i=> -(pairLevels s d i)) x := by
  let rhs (i : Fin n) := max 0 (orderRow s i d)
  let x := (orderMeasureChart s).symm rhs
  have E (i : Fin n) : orderRow s i x = rhs i := congrFun ((orderMeasureChart s).apply_symm_apply rhs) i
  refine ⟨x,?_⟩
  apply (descendingPair_feasible s s d _).mpr
  refine ⟨coords_antitone_of_adjacent s x ?_,coords_antitone_of_adjacent s (x-d) ?_⟩
  · intro i
    rw [E]
    exact le_max_left _ _
  · intro i
    rw [map_sub,E]
    exact sub_nonneg.mpr (le_max_right _ _)

theorem boxed_descending_pair_polynomial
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
    (∑ x, w x • chamberDenom (normalList
      (fun i : ((active (pairRows s t) (pairLevels t d) (p x))ᶜ : Finset _) =>
        descendingPairArrow s t i))) =
      if s=t then chamberDenom (normalList (descendingArrow s)) else 0 := by
  let a := descendingPairArrow s t
  let b := fun i=> -(pairLevels t d i)
  have leaf' (z : RealZeroSum n) (h : HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b z) :
      LeafPivot (fun i : activeConstraints (fun i=>dotPair (a i).realRoot) b z => (a i).coords) := by
    rw [show activeConstraints (fun i=>dotPair (a i).realRoot) b z =
      active (pairRows s t) (pairLevels t d) z from descendingPair_active s t d z]
    exact leaf z ((descendingPair_feasible s t d z).mp h)
  have hp' (x : X) : HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b (p x) :=
    (descendingPair_feasible s t d (p x)).mpr (hp x)
  obtain ⟨z,hz⟩ := nonempty
  have C := boxed_root_conditional_clearing a b (descendingPair_full s t)
    ⟨z,(descendingPair_feasible s t d z).mpr hz⟩ leaf' p w hp' (fun J h => by
      obtain ⟨y,hy,hJ⟩ := h
      rw [show activeConstraints (fun i=>dotPair (a i).realRoot) b y = active _ _ y
        from descendingPair_active s t d y] at hJ
      simpa only [a,b,descendingPair_active] using mass J ⟨y,(descendingPair_feasible s t d y).mp hy,hJ⟩)
  have H := descending_pair_cleared_normal s t
  change _ = _ at C
  simp only [rootChamberFace,a,b] at C
  change latticeDifferences (normalList (descendingPairArrow s t))
    (latticeIndicator (↑(rootConeAddSubmonoid (descendingPairArrow s t)) : Set (Fin (n+1) → ℤ))) = _ at H
  have E := C.trans H
  have Hsum : (∑ x, w x • chamberDenom (normalList
      (fun i : ((activeConstraints (fun i=>dotPair (descendingPairArrow s t i).realRoot)
          (fun i=> -(pairLevels t d i)) (p x))ᶜ : Finset _) => descendingPairArrow s t i))) =
      ∑ x, w x • chamberDenom (normalList
        (fun i : ((active (pairRows s t) (pairLevels t d) (p x))ᶜ : Finset _) => descendingPairArrow s t i)) := by
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg (fun J : Finset (Fin n ⊕ Fin n) => w x • chamberDenom
      (normalList (fun i : (Jᶜ : Finset _) => descendingPairArrow s t i))) (descendingPair_active s t d (p x))
  rw [Hsum] at E
  apply AddMonoidAlgebra.coeff_injective
  ext q
  by_cases eq : s=t
  · rw [ite_eq_left eq] at E ⊢
    exact congrFun E q
  · rw [ite_eq_right eq] at E ⊢
    exact congrFun E q

theorem leaf_pivot_equiv {I J V : Type*} [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (a : J → V → ℤ) (h : LeafPivot (a ∘ e)) : LeafPivot a := by
  intro S hs
  have H : (S.map e.symm.toEmbedding).Nonempty := hs.map
  obtain ⟨i,hi,v,he,hoff⟩ := h (S.map e.symm.toEmbedding) H
  refine ⟨e i,?_ ,v,he,?_⟩
  · obtain ⟨j,hj,Hj⟩ := Finset.mem_map.mp hi
    have H' : e.symm j = i := Hj
    rw [← H',e.apply_symm_apply]
    exact hj
  · intro j hj
    have mem : e.symm j ∈ (S.map e.symm.toEmbedding).erase i := by
      exact Finset.mem_erase.mpr ⟨fun h=>Finset.ne_of_mem_erase hj ((e.apply_symm_apply j).symm.trans (congrArg e h)) |>
        False.elim, Finset.mem_map.mpr ⟨j,Finset.mem_of_mem_erase hj,rfl⟩⟩
    simpa only [Function.comp_apply,e.apply_symm_apply] using hoff _ mem

theorem descending_active_leaf_of_rational_shift (s t : FinOrder (n+1))
    (x d : RealZeroSum n) (p w : Fin (n+1) → ℝ)
    (hw : LinearIndependent ℚ w)
    (h₁ : ∀ i j, x.val i-x.val j = p i-p j)
    (h₂ : ∀ i j, (x-d).val i-(x-d).val j = (p+w) i-(p+w) j) :
    LeafPivot (fun i : active (pairRows s t) (pairLevels t d) x =>
      (descendingPairArrow s t i).coords) := by
  let J := tiedIndices (orderRow s) x
  let K := tiedIndices (orderRow t) (x-d)
  have E₁ : ∀ i∈J, p (s i.castSucc)=p (s i.succ) := by
    intro i hi
    have H := (Finset.mem_filter.mp hi).2
    change x.val (s i.castSucc)-x.val (s i.succ)=0 at H
    exact sub_eq_zero.mp ((h₁ _ _).symm.trans H)
  have E₂ : ∀ i∈K, (p+w) (t i.castSucc)=(p+w) (t i.succ) := by
    intro i hi
    have H := (Finset.mem_filter.mp hi).2
    change (x-d).val (t i.castSucc)-(x-d).val (t i.succ)=0 at H
    exact sub_eq_zero.mp ((h₂ _ _).symm.trans H)
  have H := shifted_braid_active_has_leaf_pivot s t J K p w hw E₁ E₂
  apply leaf_pivot_equiv (activeSumChart s t d x)
  have S (i : J ⊕ K) :
      (descendingPairArrow s t (activeSumChart s t d x i).val).coords =
        -(Sum.elim (fun j : J=>braidArrow s j) (fun k : K=>braidArrow t k) i).coords := by
    cases i <;> apply RootArrow.reverse_coords
  intro T hn
  obtain ⟨i,hi,j,h,ho⟩ := H T hn
  refine ⟨i,hi,j,?_ ,?_⟩
  · change (descendingPairArrow s t (activeSumChart s t d x i).val).coords j = 1 ∨
      (descendingPairArrow s t (activeSumChart s t d x i).val).coords j = -1
    rw [S i]
    rcases h with h|h
    · exact Or.inr (by simp only [Pi.neg_apply,h])
    · exact Or.inl (by simp only [Pi.neg_apply,h,neg_neg])
  · intro i hi
    change (descendingPairArrow s t (activeSumChart s t d x i).val).coords j = 0
    rw [S i]
    simp only [Pi.neg_apply,ho i hi,neg_zero]

#print axioms descendingPair_feasible
#print axioms descendingPair_diagonal_nonempty
#print axioms boxed_descending_pair_polynomial
#print axioms descending_active_leaf_of_rational_shift
end KiwiLean.Speyer.Structure.Cells
