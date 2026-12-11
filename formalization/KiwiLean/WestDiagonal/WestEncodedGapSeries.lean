import KiwiLean.WestDiagonal.WestGappedWeightSum
import KiwiLean.WestDiagonal.WestActualMarkers

namespace KiwiLean.Wave56_7

open Polynomial
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R

theorem westEmptyBoundary_decode (n : Nat) (hn : 8≤n) (l r : Option Nat) :
    westEmptyBoundary (l.map (westMarkDecode n)) (r.map (westMarkDecode n)) =
      westEmptyBoundary l r := by
  cases l <;> cases r <;> simp [westEmptyBoundary,descentBit,(westMarkDecode_strictMono hn).lt_iff_lt]

theorem westNonemptyBoundary_decode (n : Nat) (hn : 8≤n) (l r : Option Nat) :
    westNonemptyBoundary (l.map (westMarkDecode n)) (r.map (westMarkDecode n)) =
      westNonemptyBoundary l r := by
  have H (a : Nat) : 3 < westMarkDecode n a ↔ 3 < a :=
    lt_iff_not_ge.trans ((westMarkDecode_le3 hn).not.trans lt_iff_not_ge.symm)
  cases l <;> cases r <;> simp [westNonemptyBoundary,H,westMarkDecode_le3 hn]

theorem westWeightGap_decode (n : Nat) (hn : 8≤n) (l r : Option Nat) (c : Option Nat) :
    westWeightGap (l.map (westMarkDecode n)) (r.map (westMarkDecode n)) c =
      westWeightGap l r c := by
  funext k
  unfold westWeightGap
  rw [westEmptyBoundary_decode n hn,westNonemptyBoundary_decode n hn]

theorem westGapFunctions_decode (n : Nat) (hn : 8≤n) (p : Option Nat) (o : List Nat)
    (cs : List (Option Nat)) :
    westGapFunctions (p.map (westMarkDecode n)) (o.map (westMarkDecode n)) cs =
      westGapFunctions p o cs := by
  induction o generalizing p cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      cases cs with
      | nil =>
        change [westWeightGap (p.map (westMarkDecode n)) ((none : Option Nat).map (westMarkDecode n)) c] =
          [westWeightGap p none c]
        rw [westWeightGap_decode n hn]
      | cons c cs => rfl
  | cons m o ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      change westWeightGap (p.map (westMarkDecode n)) ((some m).map (westMarkDecode n)) c ::
        westGapFunctions ((some m).map (westMarkDecode n)) (o.map (westMarkDecode n)) cs =
        westWeightGap p (some m) c :: westGapFunctions (some m) o cs
      rw [westWeightGap_decode n hn,ih]

noncomputable def westEncodedProfileSeries (q : List Nat × Array (Option Nat)) : P :=
  ((westGapFunctions none q.1 q.2.toList).map westWeightEGF).prod

#print axioms westGapFunctions_decode
end KiwiLean.Wave56_7
