module

public import KiwiLean.Wave44_5Support.Wave44_5Borders
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace KiwiLean.Wave44_5

abbrev Words (A : Type*) (n : ℕ) := {w : List A // w.length = n}
abbrev GoodWords (A : Type*) (n : ℕ) := {w : Words A n // Unbordered w.val}
abbrev WithShortest (A : Type*) (n m : ℕ) := {w : Words A n // IsShortestBorder w.val m}

def wordsEquivTuples (A : Type*) (n : ℕ) : Words A n ≃ (Fin n → A) where
  toFun w i := w.val[i.val]'(by rw [w.property]; exact i.isLt)
  invFun x := ⟨List.ofFn x,List.length_ofFn⟩
  left_inv w := by
    apply Subtype.ext
    apply List.ext_getElem
    · rw [List.length_ofFn, w.property]
    · intro i h _
      rw [List.getElem_ofFn]
  right_inv x := by
    funext i
    change (List.ofFn x)[i.val]'(by simp) = x i
    rw [List.getElem_ofFn]

instance {A : Type*} [Finite A] {n : ℕ} : Finite (Words A n) :=
  Finite.of_equiv _ (wordsEquivTuples A n).symm

theorem words_card {A : Type*} [Fintype A] (n : ℕ) :
    Nat.card (Words A n) = Fintype.card A ^ n := by
  classical
  rw [Nat.card_congr (wordsEquivTuples A n),Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

/-- At fixed shortest border m, the two independent choices are exactly
one unbordered prefix and one unconstrained word of length n-2m. -/
noncomputable def shortestEquivProduct {A : Type*} {n m : ℕ} (hm : 0 < m)
    (hn : 2*m ≤ n) : WithShortest A n m ≃ GoodWords A m × Words A (n-2*m) where
  toFun w := by
    obtain ⟨_,hu,hv,hgood⟩ := shortestBorder_decomposition w.val.val w.property
    exact (⟨⟨w.val.val.take m,hu⟩,hgood⟩,
      ⟨(w.val.val.drop m).take (n-2*m),by simpa only [w.val.property] using hv⟩)
  invFun v := by
    let u : List A := v.1.val.val
    let mid : List A := v.2.val
    have hu : u.length = m := v.1.val.property
    have hmid : mid.length = n-2*m := v.2.property
    let w : List A := u ++ mid ++ u
    have hw : w.length = n := by
      simp only [w,List.length_append,hu,hmid]
      omega
    refine ⟨⟨w,hw⟩,?_⟩
    rw [← hu] at hm ⊢
    exact shortestBorder_of_repeat u mid v.1.property hm
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    have H := (shortestBorder_decomposition w.val.val w.property).1
    change w.val.val = w.val.val.take m ++ (w.val.val.drop m).take (w.val.val.length-2*m) ++
      w.val.val.take m at H
    simpa only [w.val.property] using H.symm
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change ((v.1.val.val ++ v.2.val ++ v.1.val.val).take m) = _
      calc
        _ = (v.1.val.val ++ v.2.val ++ v.1.val.val).take v.1.val.val.length :=
          congrArg (fun k => (v.1.val.val ++ v.2.val ++ v.1.val.val).take k) v.1.val.property.symm
        _ = _ := by rw [List.append_assoc,List.take_append_length]
    · apply Subtype.ext
      change ((v.1.val.val ++ v.2.val ++ v.1.val.val).drop m).take (n-2*m) = _
      have H : (v.1.val.val ++ v.2.val ++ v.1.val.val).drop m = v.2.val ++ v.1.val.val := by
        calc
          _ = (v.1.val.val ++ v.2.val ++ v.1.val.val).drop v.1.val.val.length :=
            congrArg (fun k => (v.1.val.val ++ v.2.val ++ v.1.val.val).drop k) v.1.val.property.symm
          _ = _ := by rw [List.append_assoc,List.drop_append_length]
      rw [H]
      exact (congrArg (fun k => (v.2.val ++ v.1.val.val).take k) v.2.property.symm).trans
        List.take_append_length


abbrev BadWords (A : Type*) (n : ℕ) := {w : Words A n // ¬ Unbordered w.val}

theorem shortestBorder_exists {A : Type*} (w : List A) (hb : ¬ Unbordered w) :
    ∃ m, IsShortestBorder w m := by
  classical
  have H : ∃ m, IsBorder w m := by simpa [Unbordered] using hb
  exact ⟨Nat.find H,Nat.find_spec H,fun k hk => Nat.find_min H hk⟩

theorem shortestBorder_unique {A : Type*} (w : List A) (m k : ℕ)
    (hm : IsShortestBorder w m) (hk : IsShortestBorder w k) : m = k := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hk.2 m h hm.1
  · exact hm.2 k h hk.1

/-- All bordered words split without duplication by their positive
shortest border, indexed by m-1. -/
noncomputable def badWordsEquivFibres (A : Type*) (n : ℕ) :
    BadWords A n ≃ (Σ i : Fin (n/2), WithShortest A n (i.val+1)) where
  toFun w := by
    let m := Classical.choose (shortestBorder_exists w.val.val w.property)
    have hm := Classical.choose_spec (shortestBorder_exists w.val.val w.property)
    change IsShortestBorder w.val.val m at hm
    have H := shortest_border_at_most_half hm
    rw [w.val.property] at H
    have hm0 := hm.1.1
    let i : Fin (n/2) := ⟨m-1,by omega⟩
    exact ⟨i,⟨w.val,by
      have hh : i.val+1 = m := by dsimp [i]; omega
      rw [hh]
      exact hm⟩⟩
  invFun v := ⟨v.2.val,fun h => h _ v.2.property.1⟩
  left_inv w := by rfl
  right_inv v := by
    obtain ⟨i,v⟩ := v
    apply Sigma.subtype_ext
    · apply Fin.ext
      let h : ¬ Unbordered v.val.val := fun H => H _ v.property.1
      let m := Classical.choose (shortestBorder_exists v.val.val h)
      have hm := Classical.choose_spec (shortestBorder_exists v.val.val h)
      have he := shortestBorder_unique v.val.val m (i.val+1) hm v.property
      change m-1 = i.val
      omega
    · rfl


noncomputable def unborderedCount (q n : ℕ) : ℕ := Nat.card (GoodWords (Fin q) n)

theorem shortest_count {q n m : ℕ} (hm : 0 < m) (hn : 2*m ≤ n) :
    Nat.card (WithShortest (Fin q) n m) = unborderedCount q m * q ^ (n-2*m) := by
  rw [Nat.card_congr (shortestEquivProduct hm hn),Nat.card_prod,words_card,Fintype.card_fin]
  rfl

theorem total_word_count (q n : ℕ) :
    unborderedCount q n +
      (∑ i : Fin (n/2), unborderedCount q (i.val+1) * q^(n-2*(i.val+1))) = q^n := by
  classical
  have H := Nat.card_congr (Equiv.sumCompl (fun w : Words (Fin q) n => Unbordered w.val))
  rw [Nat.card_sum,words_card,Fintype.card_fin] at H
  change unborderedCount q n + Nat.card (BadWords (Fin q) n) = q^n at H
  rw [Nat.card_congr (badWordsEquivFibres (Fin q) n),Nat.card_sigma] at H
  convert H using 2
  apply Finset.sum_congr rfl
  intro i _
  exact (shortest_count (by omega) (by have := i.isLt; omega)).symm


noncomputable def borderedTerms (q n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n/2), unborderedCount q (i+1) * q^(n-2*(i+1))

theorem total_word_count_range (q n : ℕ) :
    unborderedCount q n + borderedTerms q n = q^n := by
  simpa only [borderedTerms,← Fin.sum_univ_eq_sum_range (fun i =>
    unborderedCount q (i+1) * q^(n-2*(i+1))) (n/2)] using total_word_count q n

/-- The entire generating-function recurrence, directly from the word
bijection rather than from a database of known coefficients. -/
theorem word_count_recurrence (q n : ℕ) :
    unborderedCount q (n+1) + (if (n+1)%2 = 0 then unborderedCount q ((n+1)/2) else 0)
      = q * unborderedCount q n := by
  let T (k i : ℕ) := unborderedCount q (i+1)*q^(k-2*(i+1))
  have hOld : (∑ i ∈ Finset.range (n/2), T (n+1) i) = q * borderedTerms q n := by
    unfold borderedTerms
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have H := Finset.mem_range.mp hi
    have hh : n+1-2*(i+1) = n-2*(i+1)+1 := by omega
    dsimp [T]
    rw [hh,pow_succ]
    ring
  have hNew : borderedTerms q (n+1) = q * borderedTerms q n +
      (if (n+1)%2 = 0 then unborderedCount q ((n+1)/2) else 0) := by
    by_cases h : (n+1)%2 = 0
    · have hdiv : (n+1)/2 = n/2+1 := by omega
      change ∑ i ∈ Finset.range ((n+1)/2), T (n+1) i = _
      rw [hdiv,Finset.sum_range_succ,hOld,ite_eq_left h]
      have hEx : n+1-2*(n/2+1) = 0 := by omega
      simp [T,hEx]
    · have hdiv : (n+1)/2 = n/2 := by omega
      change ∑ i ∈ Finset.range ((n+1)/2), T (n+1) i = _
      rw [hdiv,hOld,ite_eq_right h,add_zero]
  have H := total_word_count_range q (n+1)
  have H' := congrArg (q * ·) (total_word_count_range q n)
  rw [hNew,pow_succ'] at H
  rw [Nat.mul_add] at H'
  omega

#print axioms shortestEquivProduct
#print axioms total_word_count
#print axioms word_count_recurrence
end KiwiLean.Wave44_5
