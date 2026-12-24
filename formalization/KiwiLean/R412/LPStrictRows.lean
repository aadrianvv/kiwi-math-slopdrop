import KiwiLean.R412.LPSlack
import KiwiLean.R412.LPPerceptron

/-!
# R412: the strict homogeneous test for a bounded rational polytope

The first coordinate is a positive common scale. The positive
and negative coordinate rows enforce the auxiliary box. Spare
room in that box gives a quantitative strict margin on every row,
including on an original equality represented by two inequalities.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.ExactLP
open Rescale

variable {ι : Type*} {m s : ℕ} (P : System ι m) (δ : ℚ)

def affine : Row ι m → Point (m+1)
  | .inl i => pack (P.rhs i + δ) (mult (-2) (P.row i))
  | .inr (.inl j) => if j = 0 then unit 0 else mult 2 (unit 0) + unit j
  | .inr (.inr j) => if j = 0 then unit 0 else mult 2 (unit 0) - unit j

lemma affine_main (i : ι) (x : Point (m+1)) :
    dot (affine P δ (.inl i)) x = (P.rhs i+δ)*x 0 + (-2)*dot (P.row i) (tail x) := by
  rw [affine,dot_pack,dot_mult]

lemma affine_plus (i : Fin m) (x : Point (m+1)) :
    dot (affine P δ (.inr (.inl i.succ))) x = 2*x 0 + x i.succ := by
  rw [affine,ite_eq_right (Fin.succ_ne_zero i),dot_add,dot_mult,dot_unit,dot_unit]

lemma affine_minus (i : Fin m) (x : Point (m+1)) :
    dot (affine P δ (.inr (.inr i.succ))) x = 2*x 0 - x i.succ := by
  rw [affine,ite_eq_right (Fin.succ_ne_zero i),dot_sub,dot_mult,dot_unit,dot_unit]

variable {P δ} {x : Point m}

lemma affine_witness (hb : P.box) (hx : P.feasible x) (hδ : δ ≤ 1) :
    ∀ j, δ ≤ dot (affine P δ j) (pack 1 (mult (1/2) x)) := by
  rintro (i|i|i)
  · rw [affine_main]
    have he : tail (pack 1 (mult (1/2) x)) = mult (1/2) x := by
      funext j
      simp [tail,pack]
    rw [he,dot_swap,dot_mult,dot_swap]
    simp only [pack,Fin.cons_zero]
    linarith [hx i]
  · cases i using Fin.cases with
    | zero => simpa [affine,dot_unit,pack] using hδ
    | succ i =>
      rw [affine_plus]
      simp only [pack,Fin.cons_zero,Fin.cons_succ,mult]
      linarith [(abs_le.mp (hb _ hx i)).1]
  cases i using Fin.cases with
  | zero => simpa [affine,dot_unit,pack] using hδ
  | succ i =>
    rw [affine_minus]
    simp only [pack,Fin.cons_zero,Fin.cons_succ,mult]
    linarith [(abs_le.mp (hb _ hx i)).2]

lemma affine_decode {y : Point (m+1)} (hy : strict (affine P δ) y)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (slack P).feasible (pack δ (mult (y 0)⁻¹ (tail y))) := by
  have hp : 0 < y 0 := by simpa [affine,dot_unit] using hy (.inr (.inl 0))
  rw [slack_feasible]
  have hw : tail (pack δ (mult (y 0)⁻¹ (tail y))) = mult (y 0)⁻¹ (tail y) := by
    funext j
    simp [tail,pack]
  rw [hw]
  simp only [pack,Fin.cons_zero]
  refine ⟨fun i => ?_,hδ,hδ',fun j => ?_⟩
  · have hi := hy (.inl i)
    rw [affine_main] at hi
    rw [dot_swap,dot_mult,dot_swap]
    field_simp
    linarith
  have hl := hy (.inr (.inl j.succ))
  have hu := hy (.inr (.inr j.succ))
  rw [affine_plus] at hl
  rw [affine_minus] at hu
  rw [mult,tail,abs_le]
  constructor <;> field_simp <;> linarith

#print axioms affine_decode
#print axioms affine_witness
end KiwiLean.R412.Adaptive.ExactLP
