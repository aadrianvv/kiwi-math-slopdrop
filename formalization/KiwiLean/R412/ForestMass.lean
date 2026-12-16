import KiwiLean.R412.ForestLabels

/-!
# R412: the exact load of the anchor forests

At a fixed vertex the total label weight is exactly the number
of covering anchors. For a terminal set the total weight of labels
meeting that set is the sum of expected cardinalities of the used
ancestor sets in the anchor balls. In particular all these terminal
sets are fixed before the choice of a tree.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Threshold

variable {X J I : Type*} [Fintype X] [Fintype I] [Fintype J]

def localSet (G : SimpleGraph X) (a : X) (R : ℕ) (S : Finset X) :=
  S.filter fun x => G.dist a x ≤ R

def covering (G : SimpleGraph X) (o : J → X) (R : ℕ) (x : X) :=
  univ.filter fun j => G.dist (o j) x ≤ R

theorem label_mass [Nonempty I] (G : SimpleGraph X) (o : J → X)
    (L : I → SimpleGraph X) (R : ℕ) (x : X) :
    (∑ u ∈ (treeLabels G o L R).labels with labelVertex u = x,
      (treeLabels G o L R).mass u) = (covering G o R x).card := by
  rw [tree_sum G o L R (fun u => labelVertex u = x)]
  have he : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [show (↑(covering G o R x).card:ℝ) = ∑ _j ∈ covering G o R x, (1:ℝ) by simp]
  unfold covering
  rw [sum_filter]
  apply sum_congr rfl
  intro j hj
  by_cases h : G.dist (o j) x ≤ R
  · rw [ite_eq_left h,div_eq_iff he.ne',one_mul,
      show (↑(Fintype.card I):ℝ) = ∑ _i : I, (1:ℝ) by simp]
    apply sum_congr rfl
    intro i _
    norm_cast
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext w
    rw [mem_singleton]
    rw [mem_filter, and_iff_right (mem_univ _)]
    unfold labelVertex
    exact ⟨And.right,fun e => ⟨e.symm ▸ h,e⟩⟩
  · rw [ite_eq_right h,div_eq_iff he.ne',zero_mul]
    refine sum_eq_zero fun i _ => ?_
    norm_cast
    apply card_eq_zero.mpr
    ext w
    rw [mem_filter, and_iff_right (mem_univ _)]
    simp only [notMem_empty,iff_false,labelVertex]
    rintro ⟨hw,rfl⟩
    exact h hw

theorem local_ancestors (G T : SimpleGraph X) (a : X) (R : ℕ) (S : Finset X) :
    (univ.filter fun w => G.dist a w ≤ R ∧ ∃ x ∈ descendants G T a R w, x ∈ S) =
      used G T a R (localSet G a R S) := by
  ext w
  simp only [mem_filter,mem_univ,true_and,mem_descendants,mem_used,localSet]
  constructor
  · rintro ⟨_,x,hx,hS⟩
    refine ⟨x,⟨hS,?_⟩,hx⟩
    obtain ⟨p,_,_,hp⟩ := hx
    exact hp x p.start_mem_support
  · rintro ⟨x,⟨hS,_⟩,hx⟩
    refine ⟨?_,x,hx,hS⟩
    obtain ⟨p,_,_,hp⟩ := hx
    exact hp w p.end_mem_support

def forestLoad (G : SimpleGraph X) (o : J → X) (L : I → SimpleGraph X)
    (R : ℕ) (S : Finset X) :=
  ∑ u ∈ (treeLabels G o L R).labels with ∃ x ∈ (treeLabels G o L R).points u, x ∈ S,
    (treeLabels G o L R).mass u

theorem forest_load_eq (G : SimpleGraph X) (o : J → X) (L : I → SimpleGraph X)
    (R : ℕ) (S : Finset X) :
    forestLoad G o L R S = ∑ j,
      (∑ i, ((used G (L i) (o j) R (localSet G (o j) R S)).card:ℝ)) / Fintype.card I := by
  unfold forestLoad
  refine (tree_sum G o L R (fun u => ∃ x ∈ (treeLabels G o L R).points u, x ∈ S)).trans ?_
  apply sum_congr rfl
  intro j _
  apply congrArg (· / (Fintype.card I:ℝ))
  apply sum_congr rfl
  intro i _
  rw [← local_ancestors]
  congr 2

end KiwiLean.R412.Routing
