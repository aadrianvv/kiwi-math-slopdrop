import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

/-! R408 §6. Online cuts in a finite monoid. The rank of a product is
the size of its principal left ideal. Cut as soon as the rank since the
previous cut drops to the current threshold. At a cut, record the
cumulative product. Equal records give the forward absorption identity. -/
noncomputable section
namespace KiwiLean.P25b.Forward
open Finset
open scoped Classical
set_option autoImplicit false

structure Path (M : Type*) [Monoid M] where
  seg : ℕ → ℕ → M
  add : ∀ {i j k}, i ≤ j → j ≤ k → seg i j * seg j k = seg i k

variable {M : Type*} [Monoid M]

def Agree (p q : Path M) (n : ℕ) := ∀ i j, i ≤ j → j ≤ n → p.seg i j = q.seg i j

variable [Fintype M]

def ideal (x : M) := univ.image (fun a : M => a*x)

def rank (x : M) := (ideal x).card

theorem rank_le (x : M) : rank x ≤ Fintype.card M :=
  card_image_le.trans_eq card_univ

theorem sub_right (x y : M) : ideal (x*y) ⊆ ideal y := by
  intro z hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨a*x,mem_univ _,mul_assoc ..⟩

theorem rank_left (x y : M) : rank (x*y) ≤ rank x := by
  have eq : ideal (x*y) = (ideal x).image (fun a => a*y) := by
    simp only [ideal,image_image,Function.comp_def,mul_assoc]
  unfold rank
  rw [eq]
  exact card_image_le

theorem rank_right (x y : M) : rank (x*y) ≤ rank y :=
  card_le_card (sub_right x y)

theorem absorb {x y z : M} (h : rank y ≤ rank (x*y)) (e : x*y*z = x*y) : y*z = y := by
  have eq := Finset.eq_of_subset_of_card_le (sub_right x y) h
  have mem : y ∈ ideal (x*y) := by
    rw [eq]
    exact mem_image.mpr ⟨1,mem_univ _,one_mul y⟩
  obtain ⟨a,_,ha⟩ := mem_image.mp mem
  change a*(x*y) = y at ha
  calc y*z = a*(x*y)*z := by rw [ha]
       _ = y := by rw [mul_assoc,e,ha]

namespace Path

variable (p : Path M) (r a : ℕ)

def last : ℕ → ℕ
  | 0 => a
  | n+1 =>
    let b := last n
    if a < n+1 ∧ rank (p.seg b (n+1)) ≤ r then n+1 else b

theorem last_le {n : ℕ} (h : a ≤ n) : p.last r a n ≤ n := by
  induction n with
  | zero => rw [last]; omega
  | succ n ih =>
    rw [last]
    split
    · exact le_rfl
    by_cases hn : a ≤ n
    · exact (ih hn).trans (Nat.le_succ n)
    have eq : p.last r a n = a := by
      clear ih h
      induction n with
      | zero => rfl
      | succ n h' =>
        rw [last]
        rw [ite_eq_right (by omega),h' (by omega) (by omega)]
    omega

theorem prev (n : ℕ) : p.last r a n ≤ p.last r a (n+1) := by
  conv => rhs; rw [last]
  split
  · rename_i h
    exact (p.last_le r a (by omega : a ≤ n)).trans (Nat.le_succ n)
  exact le_rfl

theorem monotone : Monotone (p.last r a) :=
  monotone_nat_of_le_succ (p.prev r a)

theorem base (n : ℕ) : a ≤ p.last r a n := (p.monotone r a (Nat.zero_le n) :
    p.last r a 0 ≤ _)

theorem last_agree {q : Path M} {n : ℕ} (h : Agree p q n) :
    p.last r a n = q.last r a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,last,ih (fun i j l u => h i j l (by omega))]
    by_cases b : a ≤ n
    · rw [h _ _ ((q.last_le r a b).trans (Nat.le_succ n)) le_rfl]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem no_cut {n : ℕ} (an : a < n) (miss : p.last r a n ≠ n) :
    p.last r a n = p.last r a (n-1) ∧ r < rank (p.seg (p.last r a n) n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [last] at miss ⊢
    split at miss
    · exact (miss rfl).elim
    rename_i out
    rw [ite_eq_right out]
    exact ⟨rfl,lt_of_not_ge (fun h => out ⟨an,h⟩)⟩

theorem cut_price {i j : ℕ} (ai : a < i) (ij : i < j)
    (ci : p.last r a i = i) (cj : p.last r a j = j) :
    rank (p.seg i j) ≤ r := by
  cases j with
  | zero => omega
  | succ j =>
    have early := p.monotone r a (by omega : i ≤ j)
    have late := p.last_le r a (by omega : a ≤ j)
    rw [last] at cj
    split at cj
    · rename_i h
      rw [← p.add (by omega : i ≤ p.last r a j) (late.trans (Nat.le_succ _))]
      exact (rank_right ..).trans h.2
    omega

theorem no_cuts_between {s e : ℕ} (sa : a < s) (se : s ≤ e)
    (off : ∀ t, s ≤ t → t ≤ e → p.last r a t ≠ t) :
    p.last r a e < s ∧ ∀ t, s ≤ t → t ≤ e → p.last r a t = p.last r a e := by
  induction e, se using Nat.le_induction with
  | base =>
    have ne := off s le_rfl le_rfl
    have le := p.last_le r a sa.le
    exact ⟨by omega,fun t l h => by rw [show t=s by omega]⟩
  | succ e se ih =>
    have step := (p.no_cut r a (by omega) (off _ (by omega) le_rfl)).1
    rw [Nat.succ_sub_one] at step
    obtain ⟨lt,all⟩ := ih (fun t l h => off t l (by omega))
    exact ⟨by omega,fun t l h => by
      rcases h.eq_or_lt with rfl|u
      · rfl
      exact (all t l (by omega)).trans step.symm⟩

end Path
end KiwiLean.P25b.Forward
