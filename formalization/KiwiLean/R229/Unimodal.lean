import KiwiLean.R229.Different
import KiwiLean.R229.Same
import KiwiLean.R229.Odd
import Mathlib.Tactic

namespace KiwiLean.R229

/-- Propagation of nonincreasing and strictly decreasing steps through a finite tail. -/
def TailLaws (f : ℕ → ℤ) (e : ℕ) : Prop :=
  (∀ {k ℓ : ℕ}, k ≤ ℓ → ℓ ≤ e → f (k + 1) ≤ f k → f (ℓ + 1) ≤ f ℓ) ∧
  (∀ {k ℓ : ℕ}, k ≤ ℓ → ℓ ≤ e → f (k + 1) < f k → f (ℓ + 1) < f ℓ)

theorem le_of_steps_nonincreasing {f : ℕ → ℤ} {e k m : ℕ}
    (h : ∀ ℓ, k ≤ ℓ → ℓ < e → f (ℓ + 1) ≤ f ℓ)
    (hkm : k ≤ m) (hme : m ≤ e) : f m ≤ f k := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
      exact le_trans (h m (by omega) (by omega)) (ih (by omega))

theorem exists_nonincreasing_step_of_le {f : ℕ → ℤ} {k m : ℕ}
    (hkm : k < m) (h : f m ≤ f k) :
    ∃ ℓ, k ≤ ℓ ∧ ℓ < m ∧ f (ℓ + 1) ≤ f ℓ := by
  induction m, hkm.le using Nat.le_induction with
  | base => omega
  | succ m hkm ih =>
      by_cases hs : f (m + 1) ≤ f m
      · exact ⟨m, by omega, by omega, hs⟩
      · have hlt : f m < f (m + 1) := by omega
        have hm : f m ≤ f k := le_trans (le_of_lt hlt) h
        have hkm' : k < m := by
          by_contra! hnot
          have hkeq : k = m := by omega
          subst k
          omega
        obtain ⟨ℓ, hkℓ, hℓm, hs⟩ := ih hkm' hm
        exact ⟨ℓ, hkℓ, by omega, hs⟩

/-- A finite integer sequence whose nonincreasing and strictly decreasing steps propagate
through the tail has one maximal plateau, with strict increase before it and strict decrease
after it. -/
theorem exists_unimodal_plateau {f : ℕ → ℤ} {e : ℕ} (h : TailLaws f e) :
    ∃ m n : ℕ, m ≤ n ∧ n ≤ e ∧
      (∀ k, k < m → f k < f (k + 1)) ∧
      (∀ k, m ≤ k → k < n → f k = f (k + 1)) ∧
      (∀ k, n ≤ k → k < e → f (k + 1) < f k) := by
  classical
  let S := Finset.range (e + 1)
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  obtain ⟨a, haS, ha⟩ := Finset.exists_max_image S f hS
  let T := S.filter (fun k => f k = f a)
  have hT : T.Nonempty := ⟨a, by simp [T, haS]⟩
  let m := T.min' hT
  let n := T.max' hT
  have hmT : m ∈ T := by dsimp [m]; exact Finset.min'_mem T hT
  have hnT : n ∈ T := by dsimp [n]; exact Finset.max'_mem T hT
  have hmT' : m ∈ S ∧ f m = f a := by simpa [T] using hmT
  have hnT' : n ∈ S ∧ f n = f a := by simpa [T] using hnT
  have hmS : m ∈ S := hmT'.1
  have hnS : n ∈ S := hnT'.1
  have hmMax : f m = f a := hmT'.2
  have hnMax : f n = f a := hnT'.2
  have hmn : m ≤ n := by
    dsimp [m, n]
    exact Finset.min'_le_max' T hT
  have hmE : m ≤ e := by
    have hm := Finset.mem_range.mp (show m ∈ Finset.range (e + 1) by simpa [S] using hmS)
    omega
  have hnE : n ≤ e := by
    have hn := Finset.mem_range.mp (show n ∈ Finset.range (e + 1) by simpa [S] using hnS)
    omega
  have hbetween : ∀ j, m ≤ j → j ≤ n → f j = f a := by
    intro j hmj hjn
    by_cases hmj0 : m = j
    · subst j
      exact hmMax
    have hmjlt : m < j := by omega
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_range]
      omega
    apply le_antisymm (ha j hjS)
    by_contra! hlt
    have hjle : f j ≤ f m := by
      rw [hmMax]
      exact le_of_lt hlt
    obtain ⟨ℓ, hmℓ, hℓj, hstep⟩ :=
      exists_nonincreasing_step_of_le hmjlt hjle
    have hsteps : ∀ q, j ≤ q → q < e → f (q + 1) ≤ f q := by
      intro q hqj hqe
      apply h.1 (k := ℓ) (ℓ := q) (by omega) (by omega) hstep
    have hle : f n ≤ f j := le_of_steps_nonincreasing hsteps hjn hnE
    rw [hnMax] at hle
    omega
  refine ⟨m, n, hmn, hnE, ?_, ?_, ?_⟩
  · intro k hkm
    have hkS : k ∈ S := by
      simp only [S, Finset.mem_range]
      omega
    by_contra! hnot
    have hsteps : ∀ ℓ, k ≤ ℓ → ℓ < e → f (ℓ + 1) ≤ f ℓ := by
      intro ℓ hkℓ hℓe
      exact h.1 hkℓ (by omega) hnot
    have hle : f m ≤ f k :=
      le_of_steps_nonincreasing hsteps (Nat.le_of_lt hkm) hmE
    have heq : f k = f a := by
      apply le_antisymm (ha k hkS)
      rw [← hmMax]
      exact hle
    have hkT : k ∈ T := by
      simp only [T, Finset.mem_filter]
      exact ⟨hkS, heq⟩
    have hmk := Finset.min'_le T k hkT
    change m ≤ k at hmk
    omega
  · intro k hmk hkn
    exact (hbetween k hmk (by omega)).trans (hbetween (k + 1) (by omega) (by omega)).symm
  · intro k hnk hke
    have hn1S : n + 1 ∈ S := by
      simp only [S, Finset.mem_range]
      omega
    have hstepN : f (n + 1) < f n := by
      by_contra! hnot
      have heq : f (n + 1) = f a := by
        apply le_antisymm (ha (n + 1) hn1S)
        rw [← hnMax]
        exact hnot
      have hn1T : n + 1 ∈ T := by
        simp only [T, Finset.mem_filter]
        exact ⟨hn1S, heq⟩
      have hleN := Finset.le_max' T (n + 1) hn1T
      change n + 1 ≤ n at hleN
      omega
    exact h.2 hnk (by omega) hstepN

theorem le_of_strictIncreasing_steps {f : ℕ → ℤ} {e k m : ℕ}
    (h : ∀ ℓ, k ≤ ℓ → ℓ < e → f ℓ < f (ℓ + 1))
    (hkm : k ≤ m) (hme : m ≤ e) : f k ≤ f m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
      exact le_trans (ih (by omega)) (le_of_lt (h m (by omega) (by omega)))

theorem eq_of_flat_steps {f : ℕ → ℤ} {e k m : ℕ}
    (h : ∀ ℓ, k ≤ ℓ → ℓ < e → f ℓ = f (ℓ + 1))
    (hkm : k ≤ m) (hme : m ≤ e) : f k = f m := by
  induction m, hkm using Nat.le_induction with
  | base => exact rfl
  | succ m hkm ih =>
      exact (ih (by omega)).trans (h m (by omega) (by omega))

theorem max_plateau_of_strict_shape {f : ℕ → ℤ} {e m n : ℕ}
    (hmn : m ≤ n) (_hnE : n ≤ e)
    (hlower : ∀ k, k < m → f k < f (k + 1))
    (hflat : ∀ k, m ≤ k → k < n → f k = f (k + 1))
    (hupper : ∀ k, n ≤ k → k < e → f (k + 1) < f k) :
    (∀ k, k ≤ e → f k ≤ f m) ∧ (∀ k, m ≤ k → k ≤ n → f k = f m) := by
  have hplateau : ∀ k, m ≤ k → k ≤ n → f k = f m := by
    intro k hmk hkn
    by_cases hkm : m = k
    · subst k
      exact rfl
    have hmk' : m < k := by omega
    symm
    apply eq_of_flat_steps (e := n) (k := m) (m := k) ?_ (Nat.le_of_lt hmk') hkn
    intro ℓ hmℓ hℓn
    exact hflat ℓ hmℓ hℓn
  constructor
  · intro k hke
    by_cases hkm : k ≤ m
    · apply le_of_strictIncreasing_steps (e := m) (k := k) (m := m) ?_ hkm le_rfl
      intro ℓ hkℓ hℓm
      exact hlower ℓ hℓm
    by_cases hkn : k ≤ n
    · rw [hplateau k (by omega) hkn]
    · have hnk : n ≤ k := by omega
      have hle : f k ≤ f n := by
        apply le_of_steps_nonincreasing (e := e) (k := n) (m := k) ?_ hnk hke
        intro ℓ hnℓ hℓe
        exact le_of_lt (hupper ℓ hnℓ hℓe)
      have hnmax : f n = f m := hplateau n hmn le_rfl
      rwa [hnmax] at hle
  · exact hplateau

theorem tailLaws_hseq_of_odd {r : ℕ} {A B : Fin r → ℕ}
    (hAB : nint A = nint B) (hC : nint (cap A B) < nint A)
    (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B) :
    TailLaws (fun k : ℕ => hseq A B (k : ℤ)) (deg A) := by
  constructor
  · intro k ℓ hkℓ hℓE hstep
    simp only [Nat.cast_add, Nat.cast_one] at hstep ⊢
    exact nonincreasing_tail_of_odd hAB hC hmax hgap (k := (k : ℤ)) (ℓ := (ℓ : ℤ))
      (by exact_mod_cast (Nat.zero_le k)) (by exact_mod_cast hkℓ) (by simp only [nint]; exact_mod_cast hℓE) hstep
  · intro k ℓ hkℓ hℓE hstep
    simp only [Nat.cast_add, Nat.cast_one] at hstep ⊢
    exact strict_tail_of_odd hAB hC hmax hgap (k := (k : ℤ)) (ℓ := (ℓ : ℤ))
      (by exact_mod_cast (Nat.zero_le k)) (by exact_mod_cast hkℓ) (by simp only [nint]; exact_mod_cast hℓE) hstep

theorem tailLaws_hseq_of_shared_head {r : ℕ} {a b : ℕ} {R S : Fin r → ℕ}
    (hAB : nint (Fin.cons a R) = nint (Fin.cons b S))
    (htailA : ∀ j, R j < a) (htailB : ∀ j, S j < b)
    (hbA : threshold (Fin.cons a R) (Fin.cons b S) ≤ (a : ℤ))
    (hbB : threshold (Fin.cons a R) (Fin.cons b S) ≤ (b : ℤ))
    (hgap : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) <
      threshold (Fin.cons a R) (Fin.cons b S))
    (ha : (a : ℤ) = threshold (Fin.cons a R) (Fin.cons b S)) :
    TailLaws (fun k : ℕ => hseq (Fin.cons a R) (Fin.cons b S) (k : ℤ))
      (deg (Fin.cons a R)) := by
  constructor
  · intro k ℓ hkℓ hℓE hstep
    simp only [Nat.cast_add, Nat.cast_one] at hstep ⊢
    exact nonincreasing_tail_of_shared_head hAB htailA htailB hbA hbB hgap ha
      (k := (k : ℤ)) (ℓ := (ℓ : ℤ)) (by exact_mod_cast (Nat.zero_le k))
      (by exact_mod_cast hkℓ) (by simp only [nint]; exact_mod_cast hℓE) hstep
  · intro k ℓ hkℓ hℓE hstep
    simp only [Nat.cast_add, Nat.cast_one] at hstep ⊢
    exact strict_tail_of_shared_head hAB htailA htailB hbA hbB hgap
      (k := (k : ℤ)) (ℓ := (ℓ : ℤ)) (by exact_mod_cast (Nat.zero_le k))
      (by exact_mod_cast hkℓ) (by simp only [nint]; exact_mod_cast hℓE) hstep

theorem tailLaws_hseq_of_distinct {r : ℕ} {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) :
    TailLaws (fun k : ℕ => hseq A B (k : ℤ)) (deg A) := by
  constructor
  · intro k ℓ hkℓ hℓE hstep
    simp only [Nat.cast_add, Nat.cast_one] at hstep ⊢
    exact nonincreasing_tail_of_distinct h (k := (k : ℤ)) (ℓ := (ℓ : ℤ))
      (by exact_mod_cast (Nat.zero_le k)) (by exact_mod_cast hkℓ) (by simp only [nint]; exact_mod_cast hℓE) hstep
  · intro k ℓ hkℓ hℓE hstep
    simp only [Nat.cast_add, Nat.cast_one] at hstep ⊢
    exact strict_tail_of_distinct h (k := (k : ℤ)) (ℓ := (ℓ : ℤ))
      (by exact_mod_cast (Nat.zero_le k)) (by exact_mod_cast hkℓ) (by simp only [nint]; exact_mod_cast hℓE) hstep

theorem exists_hseq_plateau_of_odd {r : ℕ} {A B : Fin r → ℕ}
    (hAB : nint A = nint B) (hC : nint (cap A B) < nint A)
    (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B) :
    ∃ m n : ℕ, m ≤ n ∧ n ≤ deg A ∧
      (∀ k, k < m → hseq A B (k : ℤ) < hseq A B ((k + 1 : ℕ) : ℤ)) ∧
      (∀ k, m ≤ k → k < n → hseq A B (k : ℤ) = hseq A B ((k + 1 : ℕ) : ℤ)) ∧
      (∀ k, n ≤ k → k < deg A → hseq A B ((k + 1 : ℕ) : ℤ) < hseq A B (k : ℤ)) :=
  exists_unimodal_plateau (tailLaws_hseq_of_odd hAB hC hmax hgap)

theorem exists_hseq_plateau_of_shared_head {r : ℕ} {a b : ℕ} {R S : Fin r → ℕ}
    (hAB : nint (Fin.cons a R) = nint (Fin.cons b S))
    (htailA : ∀ j, R j < a) (htailB : ∀ j, S j < b)
    (hbA : threshold (Fin.cons a R) (Fin.cons b S) ≤ (a : ℤ))
    (hbB : threshold (Fin.cons a R) (Fin.cons b S) ≤ (b : ℤ))
    (hgap : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) <
      threshold (Fin.cons a R) (Fin.cons b S))
    (ha : (a : ℤ) = threshold (Fin.cons a R) (Fin.cons b S)) :
    ∃ m n : ℕ, m ≤ n ∧ n ≤ deg (Fin.cons a R) ∧
      (∀ k, k < m → hseq (Fin.cons a R) (Fin.cons b S) (k : ℤ) <
        hseq (Fin.cons a R) (Fin.cons b S) ((k + 1 : ℕ) : ℤ)) ∧
      (∀ k, m ≤ k → k < n → hseq (Fin.cons a R) (Fin.cons b S) (k : ℤ) =
        hseq (Fin.cons a R) (Fin.cons b S) ((k + 1 : ℕ) : ℤ)) ∧
      (∀ k, n ≤ k → k < deg (Fin.cons a R) →
        hseq (Fin.cons a R) (Fin.cons b S) ((k + 1 : ℕ) : ℤ) <
          hseq (Fin.cons a R) (Fin.cons b S) (k : ℤ)) :=
  exists_unimodal_plateau (tailLaws_hseq_of_shared_head hAB htailA htailB hbA hbB hgap ha)

theorem exists_hseq_plateau_of_distinct {r : ℕ} {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) :
    ∃ m n : ℕ, m ≤ n ∧ n ≤ deg A ∧
      (∀ k, k < m → hseq A B (k : ℤ) < hseq A B ((k + 1 : ℕ) : ℤ)) ∧
      (∀ k, m ≤ k → k < n → hseq A B (k : ℤ) = hseq A B ((k + 1 : ℕ) : ℤ)) ∧
      (∀ k, n ≤ k → k < deg A → hseq A B ((k + 1 : ℕ) : ℤ) < hseq A B (k : ℤ)) :=
  exists_unimodal_plateau (tailLaws_hseq_of_distinct h)

#print axioms KiwiLean.R229.exists_unimodal_plateau
#print axioms KiwiLean.R229.exists_hseq_plateau_of_odd
#print axioms KiwiLean.R229.exists_hseq_plateau_of_shared_head
#print axioms KiwiLean.R229.exists_hseq_plateau_of_distinct

end KiwiLean.R229
