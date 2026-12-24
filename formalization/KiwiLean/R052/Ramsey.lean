module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
/-! Finite Ramsey extraction for the ambient hull counts in R052. -/

namespace KiwiLean.R052
variable {α : Type*}

def MonoLevel (c : Finset α → ℕ) (k : ℕ) (S : Finset α) :=
  ∃ i, ∀ T ⊆ S, T.card = k → c T = i

/-- Thin the tail at each selected point until the color of a tuple can
be read from one of its members. One last pigeonhole step suffices. -/
theorem ramsey (α : Type*) (b k m : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset α), N ≤ S.card → ∀ c : Finset α → ℕ,
      (∀ T ⊆ S, T.card = k → c T ≤ b) →
      ∃ U ⊆ S, m ≤ U.card ∧ MonoLevel c k U := by
  classical
  induction k generalizing m with
  | zero =>
    exact ⟨m, fun S h c _ => ⟨S, Subset.rfl, h, c ∅, fun T _ ht => by
      rw [card_eq_zero.mp ht]⟩⟩
  | succ k ih =>
    have fan (l : ℕ) : ∃ N : ℕ, ∀ (S : Finset α), N ≤ S.card → ∀ c : Finset α → ℕ,
        (∀ T ⊆ S, T.card = k+1 → c T ≤ b) →
        ∃ U ⊆ S, l ≤ U.card ∧ ∃ f : α → ℕ, (∀ x ∈ U, f x ≤ b) ∧
          ∀ T ⊆ U, T.card = k+1 → ∃ x ∈ T, c T = f x := by
      induction l with
      | zero => exact ⟨0, fun _ _ _ _ => ⟨∅, empty_subset _, le_rfl, fun _ => 0,
          fun _ _ => Nat.zero_le _, fun T h ht => by simp [subset_empty.mp h] at ht⟩⟩
      | succ l step =>
        obtain ⟨n,hn⟩ := step
        obtain ⟨N,hN⟩ := ih n
        refine ⟨N+1, fun S h c hc => ?_⟩
        obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
        have tail := hN (S.erase x) (by rw [card_erase_of_mem hx]; omega)
          (fun T => c (insert x T)) (fun T ht he =>
            hc _ (insert_subset hx (ht.trans (erase_subset ..)))
              (by rw [card_insert_of_notMem (fun g => notMem_erase x S (ht g)),he]))
        obtain ⟨V,hV,hv,i,hi⟩ := tail
        have vs := hV.trans (erase_subset x S)
        obtain ⟨U,hu,hcard,f,hf,hs⟩ := hn V hv c (fun T ht => hc T (ht.trans vs))
        have xu : x ∉ U := fun g => notMem_erase x S (hV (hu g))
        refine ⟨insert x U, insert_subset hx (hu.trans vs), by
          rw [card_insert_of_notMem xu]; omega, fun y => if y = x then min i b else f y, ?_, ?_⟩
        · intro y hy
          dsimp only
          split
          · exact min_le_right ..
          · exact hf y ((mem_insert.mp hy).resolve_left ‹_›)
        intro T ht he
        by_cases hxt : x ∈ T
        · refine ⟨x,hxt,?_⟩
          have cut : T.erase x ⊆ U := fun y hy =>
            (mem_insert.mp (ht (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
          have eq := hi (T.erase x) (cut.trans hu) (by rw [card_erase_of_mem hxt]; omega)
          dsimp only at eq
          rw [insert_erase hxt] at eq
          simp only [ite_true, eq, min_eq_left (eq ▸ hc T (ht.trans
            (insert_subset hx (hu.trans vs))) he : i ≤ b)]
        · obtain ⟨y,hy,ey⟩ := hs T (fun y hy =>
            (mem_insert.mp (ht hy)).resolve_left (fun e => hxt (e ▸ hy))) he
          exact ⟨y,hy,by dsimp only; rw [ite_eq_right (show y ≠ x from fun e => hxt (e ▸ hy)), ey]⟩
    obtain ⟨N,hN⟩ := fan ((b+1)*m)
    refine ⟨N, fun S h c hc => ?_⟩
    obtain ⟨U,hu,hcard,f,hf,hs⟩ := hN S h c hc
    obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := U) (t := range (b+1)) (f := f) (n := m)
      (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hf x hx)))
      (by simp) (by simpa using hcard)
    refine ⟨_, (filter_subset _ U).trans hu, hi, i, fun T ht he => ?_⟩
    obtain ⟨x,hx,eq⟩ := hs T (ht.trans (filter_subset ..)) he
    exact eq.trans (mem_filter.mp (ht hx)).2

def Uniform (c : Finset α → ℕ) (S : Finset α) (l : ℕ) :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.card = B.card → A.card ≤ l → c A = c B

theorem uniform_ramsey (α : Type*) (b l m : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset α), N ≤ S.card → ∀ c : Finset α → ℕ,
      (∀ T ⊆ S, T.card ≤ l → c T ≤ b) →
      ∃ U ⊆ S, m ≤ U.card ∧ Uniform c U l := by
  induction l generalizing m with
  | zero =>
    refine ⟨m, fun S h c _ => ⟨S, Subset.rfl, h, ?_⟩⟩
    intro A _ B _ he ha
    rw [card_eq_zero.mp (show A.card = 0 by omega), card_eq_zero.mp (show B.card = 0 by omega)]
  | succ l ih =>
    obtain ⟨n,hn⟩ := ih m
    obtain ⟨N,hN⟩ := ramsey α b (l+1) n
    refine ⟨N, fun S h c hc => ?_⟩
    obtain ⟨V,hv,hcard,i,hi⟩ := hN S h c (fun T ht e => hc T ht e.le)
    obtain ⟨U,hu,hU,hg⟩ := hn V hcard c (fun T ht e => hc T (ht.trans hv) (by omega))
    refine ⟨U,hu.trans hv,hU,?_⟩
    intro A ha B hb he e
    by_cases h : A.card ≤ l
    · exact hg _ ha _ hb he h
    · exact (hi A (ha.trans hu) (by omega)).trans (hi B (hb.trans hu) (by omega)).symm

end KiwiLean.R052
