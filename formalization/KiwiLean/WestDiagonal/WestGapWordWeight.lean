import KiwiLean.WestDiagonal.WestGapBoundaries
import KiwiLean.WestDiagonal.WestEulerianSplit

namespace KiwiLean.Wave56_7

open Polynomial
set_option linter.unusedSimpArgs false
local notation "R" => Polynomial ℝ

def westMarkApart (m : Option Nat) (w : List Nat) : Prop :=
  ∀ a ∈ w, ∀ b, m=some b → (3<b → a<b) ∧ (b≤3 → b<a)

def westLeftBit (m : Option Nat) (w : List Nat) : Nat :=
  match m with
  | none => 0
  | some p => boundaryDesc [p] w

noncomputable def westWeightFrom (m : Option Nat) (w : List Nat) : R :=
  (X:R)^(westDescents w + westLeftBit m w)

private theorem west_first_boundary {m a : Nat} {w : List Nat}
    (h : westMarkApart (some m) (a::w)) :
    boundaryDesc [m] (a::w) = if 3<m then 1 else 0 := by
  obtain ⟨hl,hh⟩ := h a (by simp) m rfl
  by_cases H : 3<m
  · simp [boundaryDesc,descentBit,H,hl H]
  · simp [boundaryDesc,descentBit,H,not_lt_of_ge (hh (by omega)).le]

private theorem west_last_boundary {m : Nat} {w : List Nat} (hN : w ≠ [])
    (h : westMarkApart (some m) w) :
    boundaryDesc w [m] = if m≤3 then 1 else 0 := by
  have E := List.getLast?_eq_some_getLast hN
  have H := h _ (List.getLast_mem hN) m rfl
  by_cases he : m≤3
  · simp [boundaryDesc,descentBit,E,he,H.2 he]
  · simp [boundaryDesc,descentBit,E,he,not_lt_of_ge (H.1 (by omega)).le]

theorem west_gap_split_weight (l r : List Nat) (p : Option Nat) (m : Nat)
    (hp : westMarkApart p l) (hm : westMarkApart (some m) l) :
    westWeightFrom p (l++m::r) =
      (X:R)^(if l=[] then westEmptyBoundary p (some m)
        else westNonemptyBoundary p (some m)) * (X:R)^westDescents l * westWeightFrom (some m) r := by
  unfold westWeightFrom
  have H : westDescents (m::r) = westDescents r + westLeftBit (some m) r := by
    cases r with
    | nil => rfl
    | cons a r =>
      rw [westDescents_step]
      rfl
  cases l with
  | nil =>
    simp only [List.nil_append]
    rw [H]
    have h₀ : westDescents [] = 0 := rfl
    cases p <;> simp [westLeftBit,westEmptyBoundary,boundaryDesc,h₀,pow_add,mul_comm,mul_left_comm,mul_assoc]
  | cons a l =>
    have E₁ : boundaryDesc (a::l) (m::r) = if m≤3 then 1 else 0 :=
      west_last_boundary (List.cons_ne_nil _ _) hm
    have E₂ : westLeftBit p ((a::l)++m::r) = if p.any (3 < ·) then 1 else 0 := by
      cases p with
      | none => rfl
      | some p =>
        simp only [Option.any_some,decide_eq_true_eq,westLeftBit,List.cons_append]
        change boundaryDesc [p] (a::l) = if 3<p then 1 else 0
        exact west_first_boundary hp
    rw [westDescents_append,H,E₁,E₂]
    simp only [List.cons_ne_nil,ite_false,westNonemptyBoundary,Option.any_some,decide_eq_true_eq]
    rw [← pow_add,← pow_add]
    congr 1
    omega

theorem west_gap_final_weight (p : Option Nat) (l : List Nat) (hp : westMarkApart p l) :
    westWeightFrom p l =
      (X:R) ^ (if l=[] then westEmptyBoundary p none else westNonemptyBoundary p none) *
        (X:R)^westDescents l := by
  unfold westWeightFrom
  cases l with
  | nil => cases p <;> simp [westEmptyBoundary,westLeftBit,boundaryDesc]
  | cons a l =>
    have E : westLeftBit p (a::l) = if p.any (3 < ·) then 1 else 0 := by
      cases p with
      | none => rfl
      | some p => simpa [westLeftBit] using west_first_boundary hp
    simp [E,westNonemptyBoundary,pow_add,mul_comm]

#print axioms west_gap_split_weight
#print axioms west_gap_final_weight
end KiwiLean.Wave56_7
