module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Wave36_4

/-- An increasing chain in a permutation plot, encoded by its positions. -/
def Increasing {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : List (Fin n)) : Prop :=
  p.Pairwise (· < ·) ∧ (p.map σ).Pairwise (· < ·)

def IsLIS {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : List (Fin n)) : Prop :=
  Increasing σ p ∧ ∀ t, Increasing σ t → t.length ≤ p.length

def FirstCandidate {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∃ t, IsLIS σ (i::t)

theorem prepend_below {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : List (Fin n)} {i j : Fin n}
    (h : Increasing σ (j::p)) (hi : i<j) (hσ : σ i < σ j) :
    Increasing σ (i::j::p) := by
  obtain ⟨hpos,hval⟩ := h
  have H := List.pairwise_cons.mp hpos
  have V := List.pairwise_cons.mp hval
  constructor
  · apply List.pairwise_cons.mpr
    refine ⟨?_,hpos⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hi
    · exact hi.trans (H.1 x hx)
  · apply List.pairwise_cons.mpr
    refine ⟨?_,hval⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hσ
    · exact hσ.trans (V.1 x hx)

/-- Two comparable points cannot both begin a longest chain (in fact
the upper one cannot begin one even if the lower one is not optimal). -/
theorem first_candidate_no_predecessor {n : ℕ} (σ : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : FirstCandidate σ j) (i : Fin n) (hij : i<j) :
    σ j < σ i := by
  obtain ⟨p,hp⟩ := hj
  apply lt_of_le_of_ne
  · apply le_of_not_gt
    intro h
    have H := hp.2 (i::j::p) (prepend_below σ hp.1 hij h)
    simp at H
  · intro h
    exact hij.ne (σ.injective h.symm)

/-- The rightmost eligible point attains the smallest eligible value. -/
theorem rightmost_minimum_value {n : ℕ} (σ : Equiv.Perm (Fin n)) {r : Fin n}
    (hr : FirstCandidate σ r) (hright : ∀ i, FirstCandidate σ i → i ≤ r) :
    ∀ i, FirstCandidate σ i → σ r ≤ σ i := by
  intro i hi
  rcases (hright i hi).lt_or_eq with h | rfl
  · exact (first_candidate_no_predecessor σ hr i h).le
  · exact le_rfl

theorem increasing_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : List (Fin n)) :
    Increasing σ.symm (p.map σ) ↔ Increasing σ p := by
  have H : (p.map σ).map σ.symm = p := by simp [List.map_map,Function.comp_def]
  rw [Increasing,Increasing,H,and_comm]

theorem lis_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : List (Fin n)}
    (hp : IsLIS σ p) : IsLIS σ.symm (p.map σ) := by
  refine ⟨(increasing_inverse σ p).mpr hp.1,?_⟩
  intro t ht
  have ht' := (increasing_inverse σ.symm t).mpr ht
  have H := hp.2 (t.map σ.symm) ht'
  simpa only [List.length_map] using H

theorem firstCandidate_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    FirstCandidate σ.symm (σ i) ↔ FirstCandidate σ i := by
  constructor
  · rintro ⟨p,hp⟩
    have H := lis_inverse σ.symm hp
    exact ⟨p.map σ.symm, by simpa using H⟩
  · rintro ⟨p,hp⟩
    exact ⟨p.map σ,lis_inverse σ hp⟩

#print axioms rightmost_minimum_value
#print axioms firstCandidate_inverse
end KiwiLean.Wave36_4
