module

public import KiwiLean.Wave9_6EmbedDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! Splice internally disjoint monochromatic paths into a simple colored cycle.
The cyclic color sequence is stretched into constant blocks, preserving its
number of changes exactly. -/
public section
namespace KiwiLean.Wave9_6
open Finset

private def prefixSize {n : ℕ} (len : Fin n → ℕ) (j : ℕ) (hj : j ≤ n) : ℕ :=
  ∑ i : Fin j, len (Fin.castLE hj i)

private theorem prefixSize_succ {n : ℕ} (len : Fin n → ℕ) (i : Fin n) :
    prefixSize len (i.val+1) i.isLt =
      prefixSize len i.val i.isLt.le + len i := by
  unfold prefixSize
  rw [Fin.sum_univ_castSucc]
  congr 1

private theorem prefixSize_full {n : ℕ} (len : Fin n → ℕ) :
    prefixSize len n le_rfl = ∑ i, len i := by
  simp [prefixSize]

private theorem prefixSize_zero {n : ℕ} (len : Fin n → ℕ) (h : 0 ≤ n) :
    prefixSize len 0 h = 0 := by simp [prefixSize]

private theorem rotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1<n then i.val+1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · simp [h]
    · have hi : i.val<n := Fin.val_lt_last h
      simp [h,show i.val+1<n+1 by omega]

private def blockNext {n : ℕ} (len : Fin n → ℕ) (h : ∀ i, 0 < len i)
    (x : Σ i : Fin n, Fin (len i)) : Σ i : Fin n, Fin (len i) :=
  if hx : x.2.val+1<len x.1 then ⟨x.1,⟨x.2.val+1,hx⟩⟩
  else ⟨finRotate n x.1,⟨0,h _⟩⟩

private theorem finSigma_val {n : ℕ} {len : Fin n → ℕ} (x : Σ i : Fin n, Fin (len i)) :
    (finSigmaFinEquiv x).val = prefixSize len x.1.val x.1.isLt.le + x.2.val :=
  finSigmaFinEquiv_apply x

private theorem blockNext_rotate {n : ℕ} (len : Fin n → ℕ) (h : ∀ i, 0 < len i)
    (x : Σ i : Fin n, Fin (len i)) :
    finSigmaFinEquiv (blockNext len h x) =
      finRotate (∑ i, len i) (finSigmaFinEquiv x) := by
  obtain ⟨i,j⟩ := x
  let pre (i : Fin n) := prefixSize len i.val i.isLt.le
  let total := ∑ i, len i
  apply Fin.ext
  rw [rotate_val]
  by_cases hj : j.val+1<len i
  · rw [blockNext,dite_eq_left hj,finSigma_val,finSigma_val]
    change pre i+(j.val+1) = if pre i+j.val+1<total then pre i+j.val+1 else 0
    have hh := (finSigmaFinEquiv (n := len) ⟨i,⟨j.val+1,hj⟩⟩).isLt
    rw [finSigma_val] at hh
    change pre i+(j.val+1)<total at hh
    rw [ite_eq_left (by omega)]
    omega
  · have heq : j.val+1 = len i := by have := j.isLt; omega
    rw [blockNext,dite_eq_right hj,finSigma_val,finSigma_val,add_zero]
    change pre (finRotate n i) = if pre i+j.val+1<total then pre i+j.val+1 else 0
    by_cases hi : i.val+1<n
    · have hEq : finRotate n i = ⟨i.val+1,hi⟩ := by
        apply Fin.ext
        rw [rotate_val,ite_eq_left hi]
      rw [hEq]
      have hb := (finSigmaFinEquiv (n := len) ⟨⟨i.val+1,hi⟩,⟨0,h _⟩⟩).isLt
      rw [finSigma_val,add_zero] at hb
      change prefixSize len (i.val+1) hi.le < total at hb
      change prefixSize len (i.val+1) hi.le = _
      rw [prefixSize_succ] at hb ⊢
      change pre i+len i = _
      change pre i+len i < total at hb
      rw [ite_eq_left (by omega)]
      omega
    · have hi' : i.val+1=n := by have := i.isLt; omega
      have hz : (finRotate n i).val = 0 := by rw [rotate_val,ite_eq_right hi]
      have hzero : pre (finRotate n i) = 0 := by
        have he : finRotate n i = ⟨0,i.pos⟩ := Fin.ext hz
        rw [he]
        exact prefixSize_zero _ _
      have hfull := (prefixSize_succ len i).symm
      have ht : prefixSize len (i.val+1) i.isLt = total := by
        simpa only [hi'] using prefixSize_full len
      rw [ht] at hfull
      change pre i+len i = total at hfull
      rw [hzero,ite_eq_right (by omega)]

private structure Replacement {α : Type*} {n : ℕ}
    (color : α → α → Fin 3) (v : Fin n → α) (pool : Fin n → Finset α)
    (len : Fin n → ℕ) (i : Fin n) where
  point : Fin (len i+1) → α
  simple : Function.Injective point
  start : point 0 = v i
  finish : point (Fin.last (len i)) = v (finRotate n i)
  inner : ∀ j, 0<j.val → j.val<len i → point j ∈ pool i
  color_step : ∀ j : Fin (len i),
    color (point j.castSucc) (point j.succ) = color (v i) (v (finRotate n i))

private theorem replacement_of_path {α : Type*} {n : ℕ} [DecidableEq α]
    (color : α → α → Fin 3) (v : Fin n → α) (pool : Fin n → Finset α)
    (len : Fin n → ℕ) (i : Fin n)
    (h : HasPathIn (fun x y => color x y = color (v i) (v (finRotate n i)))
      (insert (v i) (insert (v (finRotate n i)) (pool i)))
      (v i) (v (finRotate n i)) (len i)) :
    Nonempty (Replacement color v pool len i) := by
  obtain ⟨l,hl,hn,hchain,hstart,hend,hin⟩ := h
  let w (j : Fin (len i+1)) : α := l[j.val]'(by omega)
  have inj : Function.Injective w := by
    intro j k he
    apply Fin.ext
    exact (hn.getElem_inj_iff).mp he
  have start : w 0 = v i := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hstart
    exact Option.some.inj hstart
  have finish : w (Fin.last (len i)) = v (finRotate n i) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hend
    have hidx : l.length-1 = len i := by omega
    change l[len i]'(by omega) = v (finRotate n i)
    exact Option.some.inj (by simpa only [hidx] using hend)
  refine ⟨w,inj,start,finish,?_,?_⟩
  · intro j hj₀ hjl
    have hm := hin (w j) (List.getElem_mem ..)
    have hs : w j ≠ v i := fun he => (Nat.ne_of_gt hj₀) (congrArg Fin.val (inj (he.trans start.symm)))
    have hf : w j ≠ v (finRotate n i) :=
      fun he => (Nat.ne_of_lt hjl) (congrArg Fin.val (inj (he.trans finish.symm)))
    simpa only [mem_insert,hs,hf,false_or] using hm
  · intro j
    exact List.isChain_iff_getElem.mp hchain j.val (by omega)

private def lastOfBlock {n : ℕ} (len : Fin n → ℕ) (h : ∀ i, 0<len i) :
    Fin n → Σ i : Fin n, Fin (len i) :=
  fun i => ⟨i,⟨len i-1,by have := h i; omega⟩⟩

private theorem next_lastOfBlock_fst {n : ℕ} (len : Fin n → ℕ) (h : ∀ i, 0<len i) (i : Fin n) :
    (blockNext len h (lastOfBlock len h i)).1 = finRotate n i := by
  have hi : ¬(len i-1+1<len i) := by have := h i; omega
  simp [blockNext,lastOfBlock,hi]

private theorem lastOfBlock_eq {n : ℕ} (len : Fin n → ℕ) (h : ∀ i, 0<len i)
    (x : Σ i : Fin n, Fin (len i)) (hx : ¬x.2.val+1<len x.1) :
    lastOfBlock len h x.1 = x := by
  obtain ⟨i,j⟩ := x
  have hj : len i-1 = j.val := by
    have hi := h i
    have hj := j.isLt
    change ¬j.val+1<len i at hx
    omega
  exact congrArg (fun t : Fin (len i) => (⟨i,t⟩ : Σ a : Fin n, Fin (len a)))
    (Fin.ext hj)

/-- Replacing each scaffold edge by a monochromatic simple path with
internals in mutually disjoint pools preserves both simplicity and the
exact number of color changes. -/
theorem expand_colored_cycle {α : Type*} {n : ℕ} [DecidableEq α]
    (color : α → α → Fin 3) (v : Fin n → α) (hv : Function.Injective v)
    (pool : Fin n → Finset α) (len : Fin n → ℕ) (hlen : ∀ i, 0<len i)
    (hsep : ∀ i j, v j ∉ pool i)
    (hdis : ∀ i j, i≠j → Disjoint (pool i) (pool j))
    (hpath : ∀ i, HasPathIn (fun x y => color x y = color (v i) (v (finRotate n i)))
      (insert (v i) (insert (v (finRotate n i)) (pool i))) (v i) (v (finRotate n i)) (len i)) :
    ∃ w : Fin (∑ i, len i) → α, Function.Injective w ∧
      CycleColorChanges color w = CycleColorChanges color v := by
  classical
  let P (i : Fin n) := (replacement_of_path color v pool len i (hpath i)).some
  let bump (i : Fin n) (j : Fin (len i)) := (P i).point j.castSucc
  have hstart (i : Fin n) (j : Fin (len i)) (h : j.val=0) : bump i j = v i := by
    have he : j.castSucc = (0 : Fin (len i+1)) := by apply Fin.ext; exact h
    change (P i).point j.castSucc = v i
    rw [he,(P i).start]
  have hpool (i : Fin n) (j : Fin (len i)) (h : j.val≠0) : bump i j ∈ pool i :=
    (P i).inner _ (Nat.pos_of_ne_zero h) j.isLt
  let lift (p : Σ i : Fin n, Fin (len i)) := bump p.1 p.2
  have hinj : Function.Injective lift := by
    rintro ⟨i,j⟩ ⟨a,b⟩ he
    change bump i j = bump a b at he
    by_cases hia : i=a
    · subst a
      have het : j.castSucc = b.castSucc := (P i).simple he
      have hb : j = b := Fin.ext (congrArg (fun x : Fin (len i+1) => x.val) het)
      subst b; rfl
    by_cases hj : j.val=0
    · rw [hstart _ _ hj] at he
      by_cases hb : b.val=0
      · rw [hstart _ _ hb] at he
        exact False.elim (hia (hv he))
      · exact False.elim (hsep a i (he ▸ hpool _ _ hb))
    · by_cases hb : b.val=0
      · rw [hstart _ _ hb] at he
        exact False.elim (hsep i a (he ▸ hpool _ _ hj))
      · exact False.elim (disjoint_left.mp (hdis i a hia) (hpool _ _ hj)
          (he ▸ hpool _ _ hb))
  let c (i : Fin n) := color (v i) (v (finRotate n i))
  let step := blockNext len hlen
  have step_color (z : Σ i : Fin n, Fin (len i)) : color (lift z) (lift (step z)) = c z.1 := by
    obtain ⟨i,j⟩ := z
    by_cases hj : j.val+1<len i
    · change color (bump i j) (lift (blockNext len hlen ⟨i,j⟩)) = c i
      rw [blockNext,dite_eq_left hj]
      exact (P i).color_step j
    · change color (bump i j) (lift (blockNext len hlen ⟨i,j⟩)) = c i
      rw [blockNext,dite_eq_right hj]
      change color (bump i j) (bump (finRotate n i) ⟨0,hlen _⟩) = c i
      rw [hstart (finRotate n i) ⟨0,hlen _⟩ rfl]
      have he : j.succ = Fin.last (len i) := by
        apply Fin.ext
        change j.val+1=len i
        have := j.isLt
        omega
      have hc := (P i).color_step j
      rw [he,(P i).finish] at hc
      exact hc
  let e := @finSigmaFinEquiv n len
  let w := lift ∘ e.symm
  have col (z : Σ i : Fin n, Fin (len i)) :
      color (w (e z)) (w (finRotate (∑ i, len i) (e z))) = c z.1 := by
    have he : finRotate (∑ i, len i) (e z) = e (step z) := (blockNext_rotate len hlen z).symm
    rw [he]
    simp only [w,Function.comp_apply,e.symm_apply_apply]
    exact step_color z
  have changed (z : Σ i : Fin n, Fin (len i)) :
      color (w (e z)) (w (finRotate (∑ i, len i) (e z))) ≠
        color (w (finRotate (∑ i, len i) (e z)))
          (w (finRotate (∑ i, len i) (finRotate (∑ i, len i) (e z)))) ↔
      c z.1 ≠ c (step z).1 := by
    have he : finRotate (∑ i, len i) (e z) = e (step z) := (blockNext_rotate len hlen z).symm
    rw [col,he,col]
  refine ⟨w,hinj.comp e.symm.injective,?_⟩
  symm
  unfold CycleColorChanges
  apply card_bij (fun i _ => e (lastOfBlock len hlen i))
  · intro i hi
    simp only [mem_filter,mem_univ,true_and] at hi ⊢
    rw [changed,next_lastOfBlock_fst]
    exact hi
  · intro i _ j _ hij
    exact congrArg Sigma.fst (e.injective hij)
  · intro j hj
    let z := e.symm j
    have he : j = e z := (e.apply_symm_apply j).symm
    rw [he] at hj
    simp only [mem_filter,mem_univ,true_and,changed] at hj
    have hz : ¬ z.2.val+1<len z.1 := by
      intro hm
      exact hj (by simp [step,blockNext,hm])
    have hs := lastOfBlock_eq len hlen z hz
    rw [← hs,next_lastOfBlock_fst] at hj
    refine ⟨z.1,mem_filter.mpr ⟨mem_univ _,hj⟩,?_⟩
    rw [hs,← he]

private theorem fill_capacities {n : ℕ} (cap : Fin n → ℕ) (t : ℕ) (ht : t ≤ ∑ i, cap i) :
    ∃ a : Fin n → ℕ, (∀ i, a i ≤ cap i) ∧ ∑ i, a i = t := by
  induction n generalizing t with
  | zero =>
    have ht₀ : t=0 := by simpa using ht
    exact ⟨Fin.elim0,fun i => i.elim0,by simp [ht₀]⟩
  | succ n ih =>
    let a₀ := min t (cap 0)
    let rest (i : Fin n) := cap i.succ
    rw [Fin.sum_univ_succ] at ht
    have hrest : t-a₀ ≤ ∑ i, rest i := by
      dsimp only [a₀,rest]; omega
    obtain ⟨a,ha,hes⟩ := ih rest (t-a₀) hrest
    refine ⟨Fin.cons a₀ a,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [a₀]
      · simpa [rest] using ha j
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hes,a₀]
      omega

/-- Every size of the same parity from n up to n+2 times the total
capacity is realized by an injective cyclic sequence with at most two
color changes. The supplies of paths at one edge never need to be
disjoint from each other because exactly one of them is selected. -/
theorem few_change_cycle_of_replacements {α : Type*} {n : ℕ} [DecidableEq α]
    (color : α → α → Fin 3) (v : Fin n → α) (hn : 3 ≤ n)
    (hv : Function.Injective v) (hc : CycleColorChanges color v ≤ 2)
    (pool : Fin n → Finset α) (cap : Fin n → ℕ)
    (hsep : ∀ i j, v j ∉ pool i)
    (hdis : ∀ i j, i≠j → Disjoint (pool i) (pool j))
    (hpath : ∀ i k, k≤cap i → HasPathIn (fun x y => color x y = color (v i) (v (finRotate n i)))
      (insert (v i) (insert (v (finRotate n i)) (pool i))) (v i) (v (finRotate n i)) (2*k+1))
    (target : ℕ) (hmin : n ≤ target) (hmax : target ≤ n+2*∑ i, cap i) (hpar : target%2=n%2) :
    HasFewChangeCycle color target := by
  let t := (target-n)/2
  have hlen : n+2*t = target := by dsimp [t]; omega
  obtain ⟨a,ha,hs⟩ := fill_capacities cap t (by omega)
  let len (i : Fin n) := 2*a i+1
  have he : (∑ i, len i) = target := by
    simp only [len,sum_add_distrib,← mul_sum,hs,sum_const_nat,card_univ,Fintype.card_fin,mul_one]
    omega
  obtain ⟨w,hw,hwc⟩ := expand_colored_cycle color v hv pool len
    (fun i => by dsimp [len]; omega) hsep hdis (fun i => hpath i _ (ha i))
  rw [← he]
  exact ⟨by omega,w,hw,hwc ▸ hc⟩

#print axioms expand_colored_cycle
#print axioms few_change_cycle_of_replacements

end KiwiLean.Wave9_6
