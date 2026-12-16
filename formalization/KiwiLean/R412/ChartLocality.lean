import KiwiLean.R412.LocalCharge
import KiwiLean.R412.BinTraversal

/-!
# R412 §§3,7,8: (4) and the form of (11) needed by final routing

A connecting chart is charged through its consecutive edge geodesics.
There is one summand per lifted copy, so repeated base labels do not
require deduplication. For positions assigned to a single edge we can
use the linear position difference directly. Both inverse applications
in the final layout (a bin, or a gap to its neighbor) have this form.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Coarse

variable {X Y : Type*}

/-- The two points at each leg may be replaced by the two endpoint
projections appropriate to that leg, within the side-rule allowance. -/
inductive Chain (d : PseudoMetricSpace Y) (D : ℝ) : Y → Y → List ℝ → Prop
  | finish {x y} (h : pdist d x y ≤ 5*D) : Chain d D x y []
  | via {x y z u v w w' a c : Y} {rest : List ℝ}
      (hx : pdist d x w ≤ 5*D) (hy : pdist d y w' ≤ 5*D)
      (hp : pdist d u w + pdist d w w' + pdist d w' v ≤ pdist d u v)
      (ha : |rho d u v x - rho d u v a| ≤ 5*D)
      (hc : |rho d u v y - rho d u v c| ≤ 5*D) (h : Chain d D y z rest) :
      Chain d D x z (|rho d u v a - rho d u v c| :: rest)

variable {d : PseudoMetricSpace Y} {x y : Y} {D b A T jump : ℝ} {g : List ℝ}

theorem Chain.cost (h : Chain d D x y g) :
    pdist d x y ≤ 5*D + g.length*(30*D) + g.sum := by
  induction h with
  | finish hh => simpa
  | @via x y z u v w w' a c r hx hy hp ha hc _ ih =>
    rw [List.sum_cons,List.length_cons,Nat.cast_succ]
    linarith [pdist_tri d x y z,charged_edge d hx hy hp ha hc]

theorem Chain.chart_bound (h : Chain d D x y g) (hD : 0 ≤ D)
    (hb : 1 ≤ b) (hl : (g.length : ℝ) ≤ b) :
    pdist d x y ≤ 50*b*D + g.sum := by
  linarith [h.cost,mul_le_mul_of_nonneg_right hl hD,mul_le_mul_of_nonneg_right hb hD]

def delta (b : ℝ) := 1000000000*(b+1)^4

theorem delta_budget (hb : 1 ≤ b) (D : ℝ) (hD : 0 ≤ D) :
    50*b*D + b*allowance b D ≤ delta b*D := by
  have hh : b ≤ b^3 := by simpa using pow_le_pow_right₀ hb (show 1 ≤ (3:ℕ) by decide)
  have he : b^3 ≤ (b+1)^4 := le_trans
    (pow_le_pow_left₀ (by linarith : 0 ≤ b) (show b ≤ b+1 by linarith) 3)
    (pow_le_pow_right₀ (by linarith : 1 ≤ b+1) (show 3 ≤ (4:ℕ) by decide))
  have hd : 50*b + b*(10000*b^2) ≤ delta b := by
    unfold delta
    linarith
  unfold allowance
  linarith [mul_le_mul_of_nonneg_right hd hD]

theorem sum_gap (hg : ∀ a ∈ g, a ≤ allowance b D) : g.sum ≤ g.length * allowance b D := by
  induction g with
  | nil => simp
  | cons a g ih =>
    rw [List.sum_cons,List.length_cons,Nat.cast_succ]
    linarith [hg a (by simp),ih (fun u hu => hg u (List.mem_cons_of_mem _ hu))]

/-- Every large coarse discrepancy must pay its ordered profile charge.
This is available from the common-edge or competing-edge comparison. -/
theorem Chain.short (h : Chain d D x y g) (hD : 0 < D) (hA : 0 < A)
    (hT : 0 < T) (hb : 1 ≤ b) (hl : (g.length : ℝ) ≤ b)
    (hc : ∀ a ∈ g, 10000*D ≤ a → Charge D A T a jump)
    (hj : jump ≤ 100 * jumpScale b A T) :
    pdist d x y ≤ delta b * D := by
  have hh (a : ℝ) (ha : a ∈ g) : a ≤ allowance b D := by
    by_contra! hbig
    have hu : 10000*D ≤ allowance b D :=
      mul_le_mul_of_nonneg_right (by nlinarith) hD.le
    exact hj.not_gt ((hc a ha (hu.trans hbig.le)).remote hD hA hT hb hbig.le)
  exact (h.chart_bound hD.le hb hl).trans ((add_le_add_right
    ((sum_gap hh).trans (mul_le_mul_of_nonneg_right hl
      (by unfold allowance; positivity))) (50*b*D)).trans (delta_budget hb D hD.le))

open Markers Routing

theorem course_local (C : Course X) (G : SimpleGraph X) (hD : 0 < D) (hA : 0 < A)
    (hT : 0 < T) (hb : 1 ≤ b)
    (hw : ∀ x ∈ C.order, ∀ y ∈ C.order, ∃ d : PseudoMetricSpace Y, ∃ u v g,
      gd G x y ≤ pdist d u v ∧ Chain d D u v g ∧ (g.length : ℝ) ≤ b ∧
      ∀ a ∈ g, 10000*D ≤ a → Charge D A T a |C.pos x - C.pos y|) :
    C.Local G (jumpScale b A T) (delta b * D) := by
  intro x hx y hy hj
  obtain ⟨d,u,v,g,hd,h,hl,hc⟩ := hw x hx y hy
  exact hd.trans (h.short hD hA hT hb hl hc hj)

end KiwiLean.R412.Coarse
