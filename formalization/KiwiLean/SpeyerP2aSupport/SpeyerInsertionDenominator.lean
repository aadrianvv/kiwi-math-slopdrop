module

public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer

/-- Product of the signed tangent weights of an ordered cone. -/
def adjacentDenom : List ℝ → ℝ
  | [] => 1
  | [_] => 1
  | a::b::xs => (b-a) * adjacentDenom (b::xs)

theorem adjacentDenom_middle (L R : List ℝ) (a b w : ℝ) :
    adjacentDenom (L++a::w::b::R)*(b-a) =
      adjacentDenom (L++a::b::R)*((w-a)*(b-w)) := by
  induction L with
  | nil =>
    simp only [List.nil_append,adjacentDenom]
    ring
  | cons x L ih =>
    cases L with
    | nil =>
      simp only [List.cons_append,List.nil_append,adjacentDenom]
      ring
    | cons z L =>
      simp only [List.cons_append,adjacentDenom]
      -- Reuse the precise identity on the suffix beginning at z.
      have H := congrArg (fun v => (z-x)*v) ih
      simpa only [List.cons_append,adjacentDenom,mul_assoc] using H

theorem adjacentDenom_append_one (L : List ℝ) (a w : ℝ) :
    adjacentDenom (L++[a,w]) = adjacentDenom (L++[a])*(w-a) := by
  induction L with
  | nil => simp [adjacentDenom]
  | cons u L ih =>
    cases L with
    | nil => simp [adjacentDenom]
    | cons v L =>
      simp only [List.cons_append,adjacentDenom] at *
      rw [ih,mul_assoc]

theorem insertion_denominator_ratio_first (a w : ℝ) (R : List ℝ)
    (h : adjacentDenom (a::R) ≠ 0) (hw : w ≠ a) :
    adjacentDenom (a::R) / adjacentDenom (w::a::R) = -(1/(w-a)) := by
  simp only [adjacentDenom]
  field_simp [h,sub_ne_zero.mpr hw,sub_ne_zero.mpr hw.symm]
  ring

theorem insertion_denominator_ratio_last (L : List ℝ) (a w : ℝ)
    (h : adjacentDenom (L++[a]) ≠ 0) (hw : w ≠ a) :
    adjacentDenom (L++[a]) / adjacentDenom (L++[a,w]) = 1/(w-a) := by
  rw [adjacentDenom_append_one]
  field_simp [h,sub_ne_zero.mpr hw]

theorem insertion_denominator_ratio_middle (L R : List ℝ) (a b w : ℝ)
    (ha : w ≠ a) (hb : w ≠ b)
    (h : adjacentDenom (L++a::w::b::R) ≠ 0) :
    adjacentDenom (L++a::b::R) / adjacentDenom (L++a::w::b::R) =
      1/(w-a) - 1/(w-b) := by
  have H := adjacentDenom_middle L R a b w
  have W : (w-a)*(b-w) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb.symm)
  calc
    _ = (b-a)/((w-a)*(b-w)) := by
      field_simp [h,W]
      nlinarith only [H]
    _ = _ := by
      field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,sub_ne_zero.mpr hb.symm]
      ring

#print axioms insertion_denominator_ratio_middle
end KiwiLean.Speyer
