module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPathDenominator
public import KiwiLean.SpeyerP2aFullSupport.SpeyerAdjacentPair

@[expose] public section

namespace KiwiLean.Speyer.Structure
open MvPolynomial
open scoped BigOperators
variable {n : ℕ} {K : Type*} [Field K]

theorem degreeOf_edge_at_left {I : Type*} [DecidableEq I] {i j : I} (h : i ≠ j) :
    (X i - X j : MvPolynomial I K).degreeOf i = 1 := by
  rw [sub_eq_add_neg,degreeOf_add_eq_of_degreeOf_lt,degreeOf_X_self]
  rw [degreeOf_neg,degreeOf_X_of_ne h,degreeOf_X_self]
  exact Nat.zero_lt_one

theorem degreeOf_edge_at_right {I : Type*} [DecidableEq I] {i j : I} (h : i ≠ j) :
    (X i - X j : MvPolynomial I K).degreeOf j = 1 := by
  rw [show (X i-X j : MvPolynomial I K) = -(X j-X i) by ring,degreeOf_neg,
    degreeOf_edge_at_left h.symm]

theorem pathDen_degreeOf (s : FinOrder (n+1)) (i : Fin (n+1)) :
    (pathDen (K:=K) s).degreeOf i =
    ∑ k : Fin n, (X (s k.castSucc)-X (s k.succ) : MvPolynomial (Fin (n+1)) K).degreeOf i := by
  unfold pathDen
  refine degreeOf_prod_eq _ _ (fun k _ => ?_)
  rw [sub_ne_zero]
  intro H
  exact Fin.castSucc_lt_succ.ne (s.injective (MvPolynomial.X_injective H))

theorem pathDegree_ge_one (s : FinOrder (n+2)) (i : Fin (n+2)) :
    1 ≤ (pathDen (K:=K) s).degreeOf i := by
  rw [pathDen_degreeOf]
  let r := s.symm i
  have hn (k : Fin (n+1)) : s k.castSucc ≠ s k.succ :=
    fun h => Fin.castSucc_lt_succ.ne (s.injective h)
  by_cases h : r.val < n+1
  · let k : Fin (n+1) := ⟨r.val,h⟩
    have hki : s k.castSucc = i := by
      rw [show k.castSucc=r from Fin.ext rfl]
      exact s.apply_symm_apply i
    have H := Finset.single_le_sum (f:=fun k : Fin (n+1) =>
          (X (s k.castSucc)-X (s k.succ) : MvPolynomial (Fin (n+2)) K).degreeOf i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [← hki,degreeOf_edge_at_left (hn k)] at H
    simpa only [hki] using H
  · let k : Fin (n+1) := ⟨n,by omega⟩
    have hki : s k.succ = i := by
      rw [show k.succ=r from Fin.ext (by have hr := r.isLt; change n+1 = r.val; omega)]
      exact s.apply_symm_apply i
    have H := Finset.single_le_sum (f:=fun k : Fin (n+1) =>
          (X (s k.castSucc)-X (s k.succ) : MvPolynomial (Fin (n+2)) K).degreeOf i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [← hki,degreeOf_edge_at_right (hn k)] at H
    simpa only [hki] using H

theorem pathDegree_ge_two (s : FinOrder (n+2)) (a : Fin (n+2))
    (hlo : 0 < a.val) (hhi : a.val < n+1) :
    2 ≤ (pathDen (K:=K) s).degreeOf (s a) := by
  rw [pathDen_degreeOf]
  let l : Fin (n+1) := ⟨a.val-1,by omega⟩
  let r : Fin (n+1) := ⟨a.val,hhi⟩
  have hl : l.succ=a := Fin.ext (by change a.val-1+1=a.val; omega)
  have hr : r.castSucc=a := Fin.ext rfl
  have hne : l ≠ r := fun h => by
    have H := congrArg Fin.val h
    change a.val-1=a.val at H
    omega
  let f (k : Fin (n+1)) :=
    (X (s k.castSucc)-X (s k.succ) : MvPolynomial (Fin (n+2)) K).degreeOf (s a)
  have H := Finset.sum_le_sum_of_subset (f:=f) (Finset.subset_univ ({l,r} : Finset (Fin (n+1))))
  have h₁ : f l=1 := by
    dsimp [f]
    rw [← hl,degreeOf_edge_at_right (fun h => Fin.castSucc_lt_succ.ne (s.injective h))]
  have h₂ : f r=1 := by
    dsimp [f]
    rw [← hr,degreeOf_edge_at_left (fun h => Fin.castSucc_lt_succ.ne (s.injective h))]
  rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,h₁,h₂] at H
  exact H

noncomputable def chamberWeight (s : FinOrder (n+2)) (basis : Fin (n+2) → Bool) (u v : K) :
    MvPolynomial (Fin (n+2)) K :=
  ∏ k, reducedFactor (X (s k)) (C u) (C v) (basis k) (decide (k.val=n+1))

theorem reducedFactor_degree_bound {I : Type*} [DecidableEq I] (i j : I) (u v : K) (b l : Bool) :
    (reducedFactor (X j) (C u) (C v) b l : MvPolynomial I K).degreeOf i ≤
      if i=j then (if b || l then 1 else 2) else 0 := by
  have h₀ (a : K) : (C a : MvPolynomial I K).degreeOf i = 0 := degreeOf_C _ _
  have hx := degreeOf_X (R:=K) i j
  have hcv := degreeOf_mul_le i (C v : MvPolynomial I K) (X j)
  have hbase := degreeOf_add_le i (X j : MvPolynomial I K) (C u)
  have hLinear := degreeOf_add_le i (1 : MvPolynomial I K) (C v * X j)
  have hTwo := degreeOf_mul_le i (1+C v*X j : MvPolynomial I K) (X j)
  cases b <;> cases l <;> by_cases he : i=j <;>
    simp [reducedFactor,he,degreeOf_C] at * <;> omega

theorem chamberWeight_degree_bound (s : FinOrder (n+2)) (basis : Fin (n+2) → Bool) (u v : K)
    (hfirst : basis 0 = true) (i : Fin (n+2)) :
    (chamberWeight s basis u v).degreeOf i ≤ (pathDen (K:=K) s).degreeOf i := by
  unfold chamberWeight
  apply (degreeOf_prod_le _ _ _).trans
  let k := s.symm i
  have hk : s k = i := s.apply_symm_apply i
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · have H := reducedFactor_degree_bound i (s k) u v (basis k) (decide (k.val=n+1))
    rw [hk] at H ⊢
    simp only [ite_true] at H
    by_cases h : basis k || decide (k.val=n+1)
    · rw [ite_eq_left h] at H
      exact H.trans (pathDegree_ge_one (K:=K) s i)
    · rw [ite_eq_right h] at H
      have hn : k.val ≠ n+1 := by intro h'; simp [h'] at h
      have hp : k ≠ 0 := by intro h'; simp [h',hfirst] at h
      have hlo : 0 < k.val := by by_contra! hh; apply hp; exact Fin.ext (by change k.val=0; omega)
      have hhi : k.val < n+1 := by have H := k.isLt; omega
      exact H.trans (hk ▸ pathDegree_ge_two (K:=K) s k hlo hhi)
  · intro j _ hj
    have H := reducedFactor_degree_bound i (s j) u v (basis j) (decide (j.val=n+1))
    have hj' : i ≠ s j := fun he => hj (s.injective (he.symm.trans hk.symm))
    simpa only [hj',ite_false,Nat.le_zero] using H

#print axioms chamberWeight_degree_bound
end KiwiLean.Speyer.Structure
