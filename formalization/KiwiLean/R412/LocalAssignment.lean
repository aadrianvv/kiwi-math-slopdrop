import KiwiLean.R412.GeometricPadding

/-!
# R412: the star of the point, not every star

The input grid is global, but each assignment test concerns only one
fixed tag. Off this deterministic support we replace the scores by a
constant vector whose affine prediction is -1. It can never have the
given assignment. Thus the padded-coordinate test needs forbidden
separation only for points actually using this chart, and no coefficient
change can affect a masked predecessor.
-/

set_option autoImplicit false
open Finset Function
open scoped Classical
noncomputable section

namespace KiwiLean.R412

variable {X Ω : Type*} {V E J : Type} {m : ℕ}

namespace SplitTree

variable (T : SplitTree V E) [Fintype E] (o : V) (leaf : J → V) (g : E) (a b : J)

def rejected :=
  let pred := T.prediction leaf g a b (T.radii o leaf 0)
  update (0 : E → ℝ) g (-1-pred)

theorem rejected_impossible (hsep : T.side g (leaf a) ≠ T.side g (leaf b)) (D : Set ℝ) :
    ¬ T.assigned o leaf g a b (T.rejected o leaf g a b) D := by
  rintro ⟨s,p,h,he,_⟩
  have hh := T.prediction_change (e := g) (z' := T.rejected o leaf g a b) (z := 0)
    o hsep (fun _ hf => update_of_ne hf _ _)
  rw [T.prediction_eq h hsep he] at hh
  simp only [rejected,update_self,Pi.zero_apply] at hh
  linarith [h.vector.nonneg (T.u g)]

end SplitTree

namespace Perturbation.Cells

variable [Fintype X] [Fintype Ω] [DecidableEq Ω] [Fintype E]
    (C : Cells X Ω E) (T : SplitTree V E) (o : V) (leaf : J → V)
    (g : E) (a b : J) (tag : Set X)

omit [DecidableEq Ω] in
def localScores (x : X) (σ : Ω → Fin m) :=
  if x ∈ tag then C.scores x σ else T.rejected o leaf g a b

theorem local_test (hm : 0 < m) {aux : Finset X} {C₂ r : ℝ} (hC : 1 ≤ C₂)
    (hc : C.covers g C₂ r) (hsep : T.side g (leaf a) ≠ T.side g (leaf b))
    (hy : ∀ x ∈ tag, ∀ σ D, T.assigned o leaf g a b (C.scores (m := m) x σ) D →
      ∀ y ∈ C.forbidden g, ∃ u ∈ aux, pdist C.D x u ≤ C₂ * pdist C.D x y)
    (bin : ℝ → Set ℝ) (hbin : ∀ t, ∀ u ∈ bin t, ∀ v ∈ bin t, |u-v| ≤ r)
    (R : (Ω → Fin m) → X → X → Prop)
    (hf : T.follows o leaf g a b C.scores bin R)
    (ht : ∀ σ x y, R σ x y → x ∈ tag ∧ y ∈ tag) :
    Tuples.StarTest (pdist C.D) aux (C.M*C₂) r R := by
  refine Tuples.StarTest.mk T o leaf g a b (C.localScores T o leaf g a b tag) bin hsep hbin ?_ ?_
  · intro σ x y h
    obtain ⟨hx,hy⟩ := ht _ _ _ h
    simpa only [localScores,hx,hy,ite_true] using hf _ _ _ h
  intro S hs x hd hh
  obtain ⟨σ,D,hσ⟩ := hh
  by_cases hx : x ∈ tag
  case neg =>
    rw [localScores,ite_eq_right hx] at hσ
    exact False.elim (T.rejected_impossible o leaf g a b hsep D hσ)
  rw [localScores,ite_eq_left hx] at hσ
  obtain ⟨y,_,he⟩ := Tuples.nearest_mem (pdist C.D) aux S hs x
  obtain ⟨s,hch,hu,hu',hp,hdiam⟩ := hc x y (he.symm ▸ hd)
  rw [he] at hu hu'
  refine ⟨s,?_,?_⟩
  · have hh : C.localScores T o leaf g a b tag x = C.scores (m := m) x :=
      funext fun _ => by simp [localScores,hx]
    rw [hh]
    refine C.single_draw hm hC hch hu hu'.le hp ?_
    intro v hv
    obtain ⟨u,hu,h⟩ := hy x hx σ D hσ v hv
    exact (Tuples.nearest_le _ (mem_union_right S hu)).trans h
  · intro v hv τ j
    have hnot : v ∉ C.cell s := by
      intro h
      exact hu'.not_ge ((Tuples.nearest_le _ (mem_union_left aux hv)).trans (hdiam v h))
    rw [localScores,localScores,C.outside_update hnot]

end Perturbation.Cells
end KiwiLean.R412
