import KiwiLean.R412.GridNoise
import KiwiLean.R412.WeightedBins

/-!
# R412 §7: concrete padding supplies the private-coordinate witnesses

The coefficient array is precisely the finite grid of (T8), with a
possible change of orientation for each edge. At the nearest-predecessor
distance a, use a cell at scale a/2 ≤ U < a. All predecessors are outside
it. At the current point the entire closed padding ball is inside, and
the separation (12) supplies the lower bound against the forbidden set.
-/

set_option autoImplicit false
open Finset Function
open scoped Classical
noncomputable section

namespace KiwiLean.R412
open Tuples

variable {X Ω : Type*} {E V J : Type} {m : ℕ}

theorem Tuples.nearest_le (d : X → X → ℝ) {S aux : Finset X} {x y : X}
    (hy : y ∈ S ∪ aux) : nearest d aux S x ≤ d x y := by
  rw [nearest,dite_eq_left (show (S ∪ aux).Nonempty from ⟨_,hy⟩)]
  exact min'_le _ _ (mem_image_of_mem _ hy)

namespace Perturbation.Cells

variable (C : Cells X Ω E)

/-- Diameter and padding at the scales needed by the nontrivial
conditional factors, indexed by the pair attaining the distance. -/
def covers (e : E) (C₂ r : ℝ) : Prop :=
  ∀ x y, 40*(C.M*C₂)*r < pdist C.D x y →
  ∃ s, C.channel s = some e ∧ pdist C.D x y ≤ 2*C.scale s ∧ C.scale s < pdist C.D x y ∧
    (∀ u, pdist C.D x u ≤ C.scale s/(8*C.M) → u ∈ C.cell s) ∧
    (∀ u ∈ C.cell s, pdist C.D x u ≤ C.scale s)

variable [Fintype X] [Fintype Ω] [DecidableEq Ω]

theorem single_draw (hm : 0 < m) {x : X} {s : Ω} {e : E} {C₂ a : ℝ}
    (hC : 1 ≤ C₂) (hs : C.channel s = some e)
    (hu : a ≤ 2*C.scale s) (hu' : C.scale s ≤ a)
    (hp : ∀ u, pdist C.D x u ≤ C.scale s/(8*C.M) → u ∈ C.cell s)
    (hy : ∀ y ∈ C.forbidden e, a ≤ C₂ * pdist C.D x y) :
    SplitTree.privateDraw e (C.scores (m := m) x) s (C.M*C₂) a := by
  refine ⟨C.scale s,C.sign e * C.multiplier x e s,hu,?_,?_⟩
  · rw [abs_mul,C.unit,one_mul,abs_of_nonneg (C.multiplier_nn _ _ _),multiplier,ite_eq_left hs]
    exact height_large C.D C.M_one hC (C.nn s) hu' hp hy
  intro σ i j
  constructor
  · intro f hf
    have hh := C.score_update x σ f s i j
    have hne : C.channel s ≠ some f := by simpa [hs,eq_comm] using hf
    rw [multiplier,ite_eq_right hne,mul_zero,mul_zero] at hh
    exact sub_eq_zero.mp hh
  · rw [C.score_update]
    have hn : (m:ℝ) ≠ 0 := by positivity
    unfold draw
    field_simp

variable [Fintype E] (T : SplitTree V E) (o : V) (leaf : J → V) (e : E) (a b : J)

/-- Every possible location on the assigned edge has the forbidden
separation. The witness auxiliary vertex may depend on the comparison. -/
def separated (m : ℕ) (aux : Finset X) (C₂ : ℝ) : Prop :=
  ∀ x σ D, T.assigned o leaf e a b (C.scores (m := m) x σ) D →
    ∀ y ∈ C.forbidden e, ∃ u ∈ aux, pdist C.D x u ≤ C₂ * pdist C.D x y

theorem private_slots (hm : 0 < m) {aux : Finset X} {C₂ r : ℝ}
    (hC : 1 ≤ C₂) (hc : C.covers e C₂ r)
    (hy : C.separated T o leaf e a b m aux C₂) :
    T.padded o leaf e a b (C.scores (m := m)) (pdist C.D) aux (C.M*C₂) r := by
  intro S hs x hd hh
  obtain ⟨σ,D,hσ⟩ := hh
  obtain ⟨y,_,he⟩ := nearest_mem (pdist C.D) aux S hs x
  obtain ⟨s,hch,hu,hu',hp,hdiam⟩ := hc x y (he.symm ▸ hd)
  rw [he] at hu hu'
  refine ⟨s,C.single_draw hm hC hch hu hu'.le hp ?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,h⟩ := hy x σ D hσ v hv
    exact (nearest_le _ (mem_union_right S hu)).trans h
  · intro v hv
    have hnot : v ∉ C.cell s := by
      intro h
      exact hu'.not_ge ((nearest_le _ (mem_union_left aux hv)).trans (hdiam v h))
    exact C.outside_update hnot

/-- A concrete geometric input to the simultaneous weighted-bin theorem. -/
theorem star_test (hm : 0 < m) {aux : Finset X} {C₂ r : ℝ}
    (hC : 1 ≤ C₂) (hc : C.covers e C₂ r)
    (hy : C.separated T o leaf e a b m aux C₂) (hsep : T.side e (leaf a) ≠ T.side e (leaf b))
    (bin : ℝ → Set ℝ) (hbin : ∀ t, ∀ u ∈ bin t, ∀ v ∈ bin t, |u-v| ≤ r)
    (R : (Ω → Fin m) → X → X → Prop)
    (hf : T.follows o leaf e a b C.scores bin R) :
    StarTest (pdist C.D) aux (C.M*C₂) r R := by
  exact StarTest.mk T o leaf e a b C.scores bin hsep hbin hf
    (C.private_slots T o leaf e a b hm hC hc hy)

end Perturbation.Cells
end KiwiLean.R412
