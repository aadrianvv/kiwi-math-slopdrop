import KiwiLean.R412.ForestGrid
import KiwiLean.R412.AnchorOrder

/-!
# R412: actual tree tickets and wrapping exceptions

The ticket mass in an anchor forest is the very same quantity as the
weight of *all* tree labels in the tested diameter band. Likewise the
tree-averaged payment for every exceptional vertex uses precisely the
original wrapping labels, so there is no extra factor for the anchors.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Bump

variable {X J I A : Type*} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  (G : SimpleGraph X) (o : J → X) (F : I → SimpleGraph X) (r : ℕ)

def bandTickets (D : PseudoMetricSpace X) (s : A → ℝ) (a : A) (j : J) (x : X) :=
  univ.filter fun i => (j,i,x) ∈ band (treeLabels G o F r) D (s a)

omit [Nonempty I] in
theorem mem_bandTickets (D : PseudoMetricSpace X) (s : A → ℝ) (a : A) (j : J) (i : I) (x : X) :
    i ∈ bandTickets G o F r D s a j x ↔ (j,i,x) ∈ band (treeLabels G o F r) D (s a) := by
  simp [bandTickets]

omit [Nonempty I] in
theorem mass_bandTickets (D : PseudoMetricSpace X) (s : A → ℝ) (a : A) (x : X) :
    mass (bandTickets G o F r D s) a x =
      observed (treeLabels G o F r) labelVertex D (s a) x := by
  rw [observed,band,filter_filter,tree_sum,mass,sum_div]
  refine sum_congr rfl fun j _ => ?_
  apply congrArg (· / (Fintype.card I:ℝ))
  have hi : ((bandTickets G o F r D s a j x).card:ℝ) =
      ∑ i : I, if i ∈ bandTickets G o F r D s a j x then (1:ℝ) else 0 := by
    simp
  rw [hi]
  apply sum_congr rfl
  intro i _
  split
  · next h =>
      have hh := (mem_filter.mp h).2
      norm_cast
      apply Eq.symm
      refine card_eq_one.mpr ⟨x,?_⟩
      ext w
      rw [mem_singleton,mem_filter,and_iff_right (mem_univ _)]
      refine ⟨fun h => h.2.2,?_⟩
      rintro rfl
      exact ⟨(mem_filter.mp (mem_filter.mp hh).1).2,(mem_filter.mp hh).2,rfl⟩
  · next h =>
      norm_cast
      apply Eq.symm
      apply card_eq_zero.mpr
      ext w
      rw [mem_filter,and_iff_right (mem_univ _),iff_false_intro (notMem_empty w),iff_false]
      rintro ⟨hw,hd,hx⟩
      change w = x at hx
      subst w
      exact h (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,hd⟩⟩)

def excluded (P : J × I × X → Prop) (j : J) (i : I) :=
  univ.filter fun w => G.dist (o j) w ≤ r ∧ P (j,i,w)

omit [Nonempty I] in
theorem exceptions_eq (P : J × I × X → Prop) :
    exceptions (excluded G o r P) =
    ∑ u ∈ (treeLabels G o F r).labels with P u, (treeLabels G o F r).mass u := by
  rw [tree_sum,exceptions,sum_div]
  rfl

namespace Scheme.Trial
variable {E : Type*} {B Z : Type} [Fintype E] [Fintype Z] [DecidableEq Z]
  [DecidableEq X] {R : Scheme X J I B Z E} (T : R.Trial) (H : R.LocalTests)

def wrapping := excluded R.graph R.anchor R.radius ((T.profileChart H).wraps T.C)

theorem exceptions_bound :
    exceptions (T.wrapping H) ≤ R.densityFactor * R.budget := by
  let Q := T.profileChart H
  let U := R.sheet.labels.labels.filter (Q.wraps T.C)
  have he : U ⊆ T.C.labels.labels := by rw [T.O.labels]; exact filter_subset _ _
  have hx := (T.chart_valid H).exceptional_all T.O.input he (fun _ hi => (mem_filter.mp hi).2)
  rw [T.O.labels] at hx
  rw [wrapping,exceptions_eq R.graph R.anchor R.trees,← T.cost_eq H,← T.budget_eq]
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ T.O.input.hk.le)
  exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (Q.loss_ge T.O.input.hb))
    (Q.initial_pos T.O.input).le)

#print axioms exceptions_bound
end Scheme.Trial
#print axioms mass_bandTickets
end KiwiLean.R412.Routing
