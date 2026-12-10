module

public import KiwiLean.Wave9_6EmbedDefs
public import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Fin

/-! The odd-cycle lower bound from the four-class colouring of Allen et al. -/
@[expose] public section
namespace KiwiLean.Wave9_6

open Finset

private theorem rotate_closed {n : ℕ} (hn : 2 ≤ n) {P : Fin n → Prop}
    (hs : ∀ i, P i → P (finRotate n i)) {i : Fin n} (hi : P i) (j : Fin n) : P j := by
  let r := finRotate n
  have moved (i : Fin n) : r i ≠ i := by
    apply Equiv.Perm.mem_support.mp
    rw [support_finRotate_of_le hn]
    exact mem_univ _
  obtain ⟨k,hk⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq (moved i) (moved j)
  rw [← hk]
  clear hk
  induction k with
  | zero => exact hi
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact hs _ ih

private theorem cycle_uses_two_labels {A : Type*} [DecidableEq A] {n : ℕ}
    (hn : 2 ≤ n) (l : Fin n → A)
    (hc : (univ.filter fun i => l i ≠ l (finRotate n i)).card ≤ 2) :
    ∃ i, ∀ j, l j = l i ∨ l j = l (finRotate n i) := by
  classical
  let r := finRotate n
  let B : Finset (Fin n) := univ.filter fun i => l i ≠ l (r i)
  by_cases hconst : ∃ a, ∀ i, l i = a
  · obtain ⟨a,ha⟩ := hconst
    let i : Fin n := ⟨0,by omega⟩
    exact ⟨i,fun j => Or.inl ((ha j).trans (ha i).symm)⟩
  have exit (a : A) (ha : a ∈ (univ.image l : Finset A)) : a ∈ B.image l := by
    by_contra hn'
    obtain ⟨i,hi,hi'⟩ := mem_image.mp ha
    have stay (j : Fin n) (hj : l j = a) : l (r j) = a := by
      by_contra hj'
      exact hn' (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,fun h => hj' (h.symm.trans hj)⟩,hj⟩)
    exact hconst ⟨a,fun j => rotate_closed hn stay hi' j⟩
  have count : (univ.image l).card ≤ 2 :=
    (card_le_card exit).trans ((card_image_le (s := B) (f := l)).trans hc)
  have someExit : ∃ i, l i ≠ l (r i) := by
    by_contra! hn'
    let i : Fin n := ⟨0,by omega⟩
    exact hconst ⟨l i,fun j => rotate_closed (P := fun j => l j = l i) hn
      (fun j h => (hn' j).symm.trans h) rfl j⟩
  obtain ⟨i,hi⟩ := someExit
  refine ⟨i,fun j => ?_⟩
  by_contra! h
  have lt := two_lt_card_iff.mpr
    ⟨l j,l i,l (r i),mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _),h.1,h.2,hi⟩
  omega

private theorem even_of_cyclic_alternation {n : ℕ} (side : Fin n → Bool)
    (hs : ∀ i, side i ≠ side (finRotate n i)) : n % 2 = 0 := by
  classical
  let L : Finset (Fin n) := univ.filter fun i => side i = true
  let R : Finset (Fin n) := univ.filter fun i => ¬side i = true
  let r := finRotate n
  have eq : L.card = R.card := by
    apply card_bij (fun i _ => r i)
    · intro i hi
      have ht := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,fun h => hs i (ht.trans h.symm)⟩
    · exact fun i _ j _ h => r.injective h
    · intro i hi
      have hf := (mem_filter.mp hi).2
      let j := r.symm i
      have hr : r j = i := r.apply_symm_apply _
      have ht : side j = true := by
        have h := hs j
        rw [show finRotate n j = i from hr] at h
        cases hj : side j <;> cases hi' : side i <;> simp_all
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,ht⟩,hr⟩
  have total : L.card+R.card=n := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => side i = true))
  omega

/-- The first three vertex classes are of size s; the last has two vertices. -/
abbrev LowerVertex (s : ℕ) := (Fin 3 × Fin s) ⊕ Fin 2

def lowerClass {s : ℕ} : LowerVertex s → Fin 4
  | .inl ⟨i,_⟩ => i.castSucc
  | .inr _ => 3

def lowerComponentLabel (x y : Fin 4) : Fin 6 :=
  match x.val, y.val with
  | 0,0 | 0,3 | 3,0 | 3,3 => 0
  | 1,2 | 2,1 => 1
  | 1,1 | 1,3 | 3,1 => 2
  | 0,2 | 2,0 => 3
  | 2,2 | 2,3 | 3,2 => 4
  | _,_ => 5

def lowerLabelColour (e : Fin 6) : Fin 3 := ⟨e.val / 2,by omega⟩

/-- Red labels 0,1; green labels 2,3; blue labels 4,5. -/
def lowerColour {s : ℕ} (x y : LowerVertex s) : Fin 3 :=
  lowerLabelColour (lowerComponentLabel (lowerClass x) (lowerClass y))

private theorem label_symm : ∀ x y, lowerComponentLabel x y = lowerComponentLabel y x := by decide

theorem lowerColour_symm (s : ℕ) (x y : LowerVertex s) :
    lowerColour x y = lowerColour y x := by
  rw [lowerColour,lowerColour,label_symm]

private theorem label_continuity : ∀ x y z,
    lowerLabelColour (lowerComponentLabel x y) = lowerLabelColour (lowerComponentLabel y z) →
    lowerComponentLabel x y = lowerComponentLabel y z := by decide

/-- Any pair of incident labels that reaches all three large classes puts every
permitted edge across some one-class cut. This is a finite four-class check. -/
private theorem label_pair_cut : ∀ a b : Fin 6,
    (∃ x y z : Fin 4, lowerComponentLabel x y = a ∧ lowerComponentLabel y z = b) →
    (∀ t : Fin 3, ∃ y, lowerComponentLabel t.castSucc y = a ∨ lowerComponentLabel t.castSucc y = b) →
    ∃ z : Fin 4, ∀ x y, lowerComponentLabel x y = a ∨ lowerComponentLabel x y = b →
      (decide (x=z)) ≠ (decide (y=z)) := by decide

private theorem visits_all_large {s : ℕ} {v : Fin (2*s+3) → LowerVertex s}
    (hv : Function.Injective v) (j : Fin 3) : ∃ i, lowerClass (v i) = j.castSucc := by
  by_contra! h
  let A := ({i : Fin 3 // i ≠ j} × Fin s) ⊕ Fin 2
  let f (i : Fin (2*s+3)) : A :=
    match he : v i with
    | .inl ⟨j',u⟩ => .inl (⟨j',fun hh => h i (by simp [he,hh,lowerClass])⟩,u)
    | .inr u => .inr u
  let g (a : A) : LowerVertex s := a.map (fun a => (a.1.val,a.2)) id
  have left (i : Fin (2*s+3)) : g (f i) = v i := by
    dsimp [g,f]
    split <;> simp_all
  have inj : Function.Injective f := by
    intro i k he
    exact hv ((left i).symm.trans ((congrArg g he).trans (left k)))
  have card := Fintype.card_le_of_injective f inj
  have small : Fintype.card {i : Fin 3 // i ≠ j} = 2 := by
    rw [Fintype.card_subtype_compl (fun i : Fin 3 => i = j),Fintype.card_subtype_eq,
      Fintype.card_fin]
  simp only [A,Fintype.card_sum,Fintype.card_prod,small,Fintype.card_fin] at card
  omega

/-- The four-class colouring on 3s+2 vertices avoids every (2s+3)-cycle
with at most two colour changes. -/
theorem lower_colour_no_odd_cycle (s : ℕ) :
    ¬ HasFewChangeCycle (@lowerColour s) (2*s+3) := by
  rintro ⟨hn,v,inj,hchanges⟩
  let n := 2*s+3
  let r := finRotate n
  let cls (i : Fin n) := lowerClass (v i)
  let l (i : Fin n) := lowerComponentLabel (cls i) (cls (r i))
  have changes : (univ.filter fun i => l i ≠ l (r i)).card ≤ 2 := by
    refine (card_le_card (t := univ.filter fun i =>
      lowerColour (v i) (v (r i)) ≠ lowerColour (v (r i)) (v (r (r i)))) ?_).trans hchanges
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hi).2
      (label_continuity (cls i) (cls (r i)) (cls (r (r i))) h)⟩
  obtain ⟨i,ht⟩ := cycle_uses_two_labels (by omega : 2 ≤ n) l changes
  have reaches (j : Fin 3) :
      ∃ y, lowerComponentLabel j.castSucc y = l i ∨ lowerComponentLabel j.castSucc y = l (r i) := by
    obtain ⟨k,hk⟩ := visits_all_large inj j
    exact ⟨cls (r k),by rw [← hk]; exact ht k⟩
  obtain ⟨z,hz⟩ := label_pair_cut (l i) (l (r i))
    ⟨cls i,cls (r i),cls (r (r i)),rfl,rfl⟩ reaches
  have even := even_of_cyclic_alternation (fun i => decide (cls i = z))
    (fun j => hz (cls j) (cls (r j)) (ht j))
  change (2*s+3)%2=0 at even
  omega

/-- The lower bound on the same finite type used in the upper-bound theorem. -/
theorem lower_counterexample (s : ℕ) :
    ∃ color : Fin (3*s+2) → Fin (3*s+2) → Fin 3,
      (∀ x y, color x y = color y x) ∧ ¬ HasFewChangeCycle color (2*s+3) := by
  have card : Fintype.card (LowerVertex s) = 3*s+2 := by simp
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun x y => lowerColour (e x) (e y),fun _ _ => lowerColour_symm _ _ _,?_⟩
  rintro ⟨hn,v,inj,hc⟩
  exact lower_colour_no_odd_cycle s ⟨hn,e ∘ v,e.injective.comp inj,hc⟩

#print axioms lower_counterexample

end KiwiLean.Wave9_6
