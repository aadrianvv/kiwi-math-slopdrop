import KiwiLean.R412.PanelJobs

/-!
# R412: actual reconstruction with no supplied assignment

At every vertex and every possible draw a maximizing leaf pair
can be taken distinct. On a segment this follows from both strict
extension margins; otherwise root-path scores are dominated by the
common terminal extension. In both cases choose the separating
edge of the balancing pair. The resulting location is certified
against an actual, pre-enumerated assignment of this tag.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Panel
open Adaptive Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  {c : B} (P : R.Panel c) (T : R.Trial) (H : R.LocalTests)
  (W : Series T.D (levels (Fintype.card X)) R.M)
  (σ : Grid X E R.b) (ha : ∃ u, R.aux u) (x : X)

abbrev values := (P.fields T H W).scores x σ

include ha

theorem separate :
    (P.tree T H).separatedDiagonal P.o P.leaf (P.values T H W σ x) := by
  let M := P.margins T H
  rcases P.form with ⟨hb,ho,hf⟩|⟨e,he,hu,hl,hb,hf⟩
  · apply (P.tree T H).roomy P.o P.leaf _ (U := T.cap) P.root P.spans ho
    · intro f
      have hh := P.S.score_bound T H M W ha f x σ
      have hz : M.left f = 0 := by simp [M,margins,hb]
      rw [hz,zero_add] at hh
      exact hh
    intro i
    obtain ⟨f,he,ht⟩ := hf i
    have hc : (Fintype.card P.F:ℝ) ≤ R.b :=
      (Nat.cast_le.mpr P.edge_count).trans H.edge_count
    exact ⟨f,he,(T.term_length H hc).trans_le (P.terminal T H ht)⟩
  apply (P.tree T H).single_edge P.o P.leaf _ (e := e) he hu P.spans hl
  obtain ⟨hl,hr⟩ := P.S.margin T H M W ha e x σ
  have h₁ : M.left e = T.extra (P.S.name e) := by simp [M,margins,hb]
  have h₂ : M.right e = T.extra (P.S.name e) := by simp [M,margins,hf]
  have hm := T.extra_large H (P.S.name e)
  constructor
  · exact lt_of_lt_of_le (sub_pos.mpr (h₁.symm ▸ hm)) hl
  exact lt_of_le_of_lt hr (add_lt_add_right (h₂.symm ▸ hm) _)

omit ha in
def Realized (p : P.Pick) (t : ℝ) :=
  ∃ s, Balanced (P.tree T H).metric P.leaf
    ((P.tree T H).radii P.o P.leaf (P.values T H W σ x))
    p.val.2.1 p.val.2.2 s ((P.tree T H).onEdge p.val.1 t)

theorem choose_pick : ∃ p : P.Pick, ∃ t, 0 ≤ t ∧ t ≤ (P.tree T H).cost p.val.1 ∧
    P.Realized T H W σ x p t := by
  obtain ⟨a,b,e,t,s,_,hs,ht,hu,h,_⟩ := (P.tree T H).reconstruct P.leaf _
    (P.separate T H W σ ha x)
  exact ⟨⟨(e,a,b),hs⟩,t,ht,hu,s,h⟩

omit ha in
theorem Realized.assigned {P : R.Panel c} {p : P.Pick} {t : ℝ}
    (h : P.Realized T H W σ x p t) :
    (P.tree T H).assigned P.o P.leaf p.val.1 p.val.2.1 p.val.2.2
      (P.values T H W σ x) {t} := by
  obtain ⟨s,hs⟩ := h
  refine ⟨s,_,hs,?_,?_⟩
  · simp [SplitTree.onEdge,(P.tree T H).start,(P.tree T H).finish]
  · simp [SplitTree.onEdge,(P.tree T H).start]

end KiwiLean.R412.Routing.Scheme.Panel
