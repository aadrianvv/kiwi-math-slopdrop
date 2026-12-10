import KiwiLean.Wave36_5Induction
import Mathlib.InformationTheory.Hamming
import Mathlib.Combinatorics.SimpleGraph.Diam

namespace KiwiLean.Wave36_5Kendall
open Finset SimpleGraph
open KiwiLean.Wave36_5Induction

abbrev P (n : ℕ) := Equiv.Perm (Fin (n+1))

def orderBits {n : ℕ} (p : P n) (a : Fin (n+1) × Fin (n+1)) : Bool :=
  decide (p.symm a.1 < p.symm a.2)

private theorem swap_order_preserve {n : ℕ} (i : Fin n) (x y : Fin (n+1))
    (hxy : ¬ (x=i.castSucc ∧ y=i.succ)) (hyx : ¬ (x=i.succ ∧ y=i.castSucc)) :
    adjSwap i x < adjSwap i y ↔ x < y := by
  by_cases hx : x=i.castSucc <;> by_cases hy : y=i.castSucc <;>
    by_cases hz : x=i.succ <;> by_cases ht : y=i.succ <;>
    simp_all [adjSwap,Equiv.swap_apply_def,Fin.ext_iff] <;>
    (try simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *) <;> omega

theorem hamming_adj_le {n : ℕ} (p : P n) (i : Fin n) :
    hammingDist (orderBits p) (orderBits (p*adjSwap i)) ≤ 2 := by
  classical
  let a := (p i.castSucc,p i.succ)
  let b := (p i.succ,p i.castSucc)
  have h : (univ.filter fun q => orderBits p q ≠ orderBits (p*adjSwap i) q) ⊆ {a,b} := by
    intro q hq
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have e₁ : ¬ (p.symm q.1=i.castSucc ∧ p.symm q.2=i.succ) := by
      rintro ⟨hl,hr⟩
      exact hn.1 (Prod.ext (by dsimp [a,b]; rw [← hl,p.apply_symm_apply]) (by dsimp [a,b]; rw [← hr,p.apply_symm_apply]))
    have e₂ : ¬ (p.symm q.1=i.succ ∧ p.symm q.2=i.castSucc) := by
      rintro ⟨hl,hr⟩
      exact hn.2 (Prod.ext (by dsimp [a,b]; rw [← hl,p.apply_symm_apply]) (by dsimp [a,b]; rw [← hr,p.apply_symm_apply]))
    have s := swap_order_preserve i (p.symm q.1) (p.symm q.2) e₁ e₂
    have es : (adjSwap i).symm = adjSwap i := by simp [adjSwap]
    have E : orderBits p q = orderBits (p*adjSwap i) q := by
      unfold orderBits
      change decide (p.symm q.1 < p.symm q.2) =
        decide ((adjSwap i).symm (p.symm q.1) < (adjSwap i).symm (p.symm q.2))
      simp only [es,s]
    exact (mem_filter.mp hq).2 E
  have hh := card_le_card h
  change hammingDist (orderBits p) (orderBits (p * adjSwap i)) ≤ 2
  rw [hammingDist]
  calc
    _ ≤ ({a,b}:Finset _).card := hh
    _ ≤ 2 := (card_insert_le _ _).trans (by simp)

#print axioms hamming_adj_le

theorem hamming_reversal {n : ℕ} (p : P n) :
    hammingDist (orderBits p) (orderBits (p*Fin.revPerm)) = (n+1)*n := by
  classical
  have E : (univ.filter fun q => orderBits p q ≠ orderBits (p*Fin.revPerm) q) =
      (univ : Finset (Fin (n+1))).offDiag := by
    ext q
    simp only [mem_filter,mem_univ,true_and,mem_offDiag]
    unfold orderBits
    change (decide (p.symm q.1 < p.symm q.2) ≠ decide (Fin.rev (p.symm q.1) < Fin.rev (p.symm q.2))) ↔ _
    have e : Fin.rev (p.symm q.1) < Fin.rev (p.symm q.2) ↔ p.symm q.2 < p.symm q.1 := by
      rw [Fin.rev_lt_iff,Fin.rev_rev]
    rcases lt_trichotomy (p.symm q.1) (p.symm q.2) with h | h | h
    · have hne : q.1 ≠ q.2 := fun e => h.ne (congrArg p.symm e)
      simp [h,e,not_lt_of_ge h.le,hne]
    · have he := p.symm.injective h
      simp [he]
    · have hne : q.1 ≠ q.2 := fun e => h.ne (congrArg p.symm e.symm)
      simp [h,e,not_lt_of_ge h.le,hne]
  rw [hammingDist,E,offDiag_card,card_univ,Fintype.card_fin]
  nth_rewrite 3 [← Nat.mul_one (n+1)]
  rw [← Nat.mul_sub_left_distrib]
  simp

def swapGraph (n : ℕ) : SimpleGraph (P n) where
  Adj p q := ∃ i : Fin n, q = p*adjSwap i
  symm := ⟨by
    rintro p q ⟨i,rfl⟩
    refine ⟨i,?_⟩
    rw [mul_assoc]
    simp [adjSwap]
  ⟩
  loopless := ⟨by
    rintro p ⟨i,h⟩
    have H := congrFun (congrArg Equiv.toFun h) i.castSucc
    have hh : p i.castSucc = p i.succ := by simpa [adjSwap,Equiv.Perm.mul_apply] using H
    have e := congrArg Fin.val (p.injective hh)
    simp at e
  ⟩

theorem hamming_walk_le {n : ℕ} {p q : P n} (w : (swapGraph n).Walk p q) :
    hammingDist (orderBits p) (orderBits q) ≤ 2*w.length := by
  induction w with
  | nil => simp
  | @cons p r q h w ih =>
    obtain ⟨i,hr⟩ := h
    have he : hammingDist (orderBits p) (orderBits r) ≤ 2 := hr ▸ hamming_adj_le p i
    have hh := hammingDist_triangle (orderBits p) (orderBits r) (orderBits q)
    change _ ≤ 2*(w.length+1)
    omega

/-- Reversal requires at least n(n+1)/2 adjacent swaps. The statement
is unconditional for every walk and does not assume the graph metric. -/
theorem reversal_walk_lower {n : ℕ} (p : P n) (w : (swapGraph n).Walk p (p*Fin.revPerm)) :
    (n+1)*n ≤ 2*w.length := by
  simpa only [hamming_reversal] using hamming_walk_le w

#print axioms reversal_walk_lower

theorem swapGraph_connected (n : ℕ) : (swapGraph n).Connected := by
  constructor
  intro p q
  have H (s : P n) : ∀ p : P n, Nonempty ((swapGraph n).Walk p (p*s)) := by
    have mem : s ∈ Submonoid.closure (Set.range (fun j : Fin n => adjSwap j)) := by
      exact (Equiv.Perm.mclosure_swap_castSucc_succ n) ▸ Submonoid.mem_top _
    refine Submonoid.closure_induction (motive:=fun s _ =>
      ∀ p : P n, Nonempty ((swapGraph n).Walk p (p*s))) ?_ ?_ ?_ mem
    · rintro _ ⟨i,rfl⟩ a
      exact ⟨.cons ⟨i,rfl⟩ .nil⟩
    · intro a
      simpa using (show Nonempty ((swapGraph n).Walk a a) from ⟨.nil⟩)
    · intro s t _ _ hs ht a
      obtain ⟨S⟩ := hs a
      obtain ⟨T⟩ := ht (a*s)
      simpa only [mul_assoc] using (show Nonempty ((swapGraph n).Walk a ((a*s)*t)) from ⟨S.append T⟩)
  change Nonempty ((swapGraph n).Walk p q)
  simpa using H (p⁻¹*q) p

theorem reversal_dist_lower (n : ℕ) (p : P n) :
    (n+1)*n ≤ 2*(swapGraph n).dist p (p*Fin.revPerm) := by
  obtain ⟨w,hw⟩ := (swapGraph_connected n).exists_walk_length_eq_dist p (p*Fin.revPerm)
  simpa only [hw] using reversal_walk_lower p w

#print axioms reversal_dist_lower
end KiwiLean.Wave36_5Kendall
