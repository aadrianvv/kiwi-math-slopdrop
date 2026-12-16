import KiwiLean.R412.StarCharts
import Mathlib.Data.Finset.Max

/-!
# R412 §6, TREE-HOST §5: balancing a pair of leaves

Work with a tree pseudometric on the vertices, allowing zero-length
edges. A point on a segment is recorded by its distances to the
vertices. The four-point inequality directly gives the distance vector
of the balanced point; there is no need to appeal to an external Helly
theorem or to select a point from an infinite metric realization.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412

variable {V J : Type*}

/-- The tree four-point inequality, including repeated arguments. -/
def FourPoint (D : PseudoMetricSpace V) : Prop :=
  ∀ x y a b, pdist D x y + pdist D a b ≤
    max (pdist D x a + pdist D y b) (pdist D x b + pdist D y a)

/-- Distances from one new point, with the old pseudometric unchanged. -/
structure DistanceVector (D : PseudoMetricSpace V) (p : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  upper : ∀ u v, p u ≤ pdist D u v + p v
  lower : ∀ u v, pdist D u v ≤ p u + p v

/-- Twice the lower bound on the minimax radius supplied by leaf pair i,j. -/
def pairScore (D : PseudoMetricSpace V) (leaf : J → V) (r : J → ℝ) (i j : J) :=
  pdist D (leaf i) (leaf j) - r i - r j

/-- A certificate for the minimax problem (T9). A maximizing pair is
stored even in degenerate cases. The extension hypothesis below
guarantees that its two indices are distinct in the application. -/
structure Balanced (D : PseudoMetricSpace V) (leaf : J → V) (r : J → ℝ)
    (a b : J) (s : ℝ) (p : V → ℝ) : Prop where
  vector : DistanceVector D p
  score : pairScore D leaf r a b = 2*s
  maximal : ∀ i j, pairScore D leaf r i j ≤ 2*s
  bounded : ∀ i, p (leaf i) - r i ≤ s
  at_left : p (leaf a) = r a + s
  at_right : p (leaf b) = r b + s
  formula : ∀ x, p x = max (pdist D x (leaf a) - r a - s)
    (pdist D x (leaf b) - r b - s)

variable {D : PseudoMetricSpace V} {leaf : J → V} {r : J → ℝ}
  {a b : J} {s : ℝ} {p : V → ℝ}

theorem balance_of_max_pair (hD : FourPoint D)
    (hmax : ∀ i j, pairScore D leaf r i j ≤ pairScore D leaf r a b) :
    ∃ (s : ℝ) (p : V → ℝ), Balanced D leaf r a b s p := by
  let s := pairScore D leaf r a b / 2
  have he : pairScore D leaf r a b = 2*s := by unfold s; ring
  have hm (i j : J) : pairScore D leaf r i j ≤ 2*s := (hmax i j).trans_eq he
  have dist (i j : J) : pdist D (leaf i) (leaf j) ≤ r i + s + (r j + s) := by
    have := hm i j
    unfold pairScore at this
    linarith
  have hab : pdist D (leaf a) (leaf b) = r a + s + (r b + s) := by
    unfold pairScore at he
    linarith
  let p (x : V) := max (pdist D x (leaf a) - r a - s) (pdist D x (leaf b) - r b - s)
  have hl (x : V) : pdist D x (leaf a) ≤ p x + r a + s := by
    have hh : pdist D x (leaf a) - r a - s ≤ p x := le_max_left _ _
    linarith
  have hr (x : V) : pdist D x (leaf b) ≤ p x + r b + s := by
    have hh : pdist D x (leaf b) - r b - s ≤ p x := le_max_right _ _
    linarith
  have low (x y : V) : pdist D x y ≤ p x + p y := by
    have h := hD x y (leaf a) (leaf b)
    rcases le_max_iff.mp h with h|h
    · linarith [hl x,hr y]
    · linarith [hr x,hl y]
  have bd (i : J) : p (leaf i) - r i ≤ s := by
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith [dist i a]) (by linarith [dist i b])
  refine ⟨s,p,⟨⟨?_,?_,low⟩,he,hm,bd,?_,?_,fun _ => rfl⟩⟩
  · intro x
    have := low x x
    rw [pdist_zero] at this
    linarith
  · intro x y
    apply max_le
    · linarith [pdist_tri D x y (leaf a),hl y]
    · linarith [pdist_tri D x y (leaf b),hr y]
  · linarith [low (leaf a) (leaf b),bd a,bd b]
  · linarith [low (leaf a) (leaf b),bd a,bd b]

/-- A finite maximization finds an optimal point. -/
theorem exists_balance [Fintype J] [Nonempty J] (hD : FourPoint D)
    (leaf : J → V) (r : J → ℝ) :
    ∃ a b s p, Balanced D leaf r a b s p := by
  classical
  obtain ⟨⟨a,b⟩,_,h⟩ := exists_max_image (univ : Finset (J × J))
    (fun ij => pairScore D leaf r ij.1 ij.2) univ_nonempty
  obtain ⟨s,p,hp⟩ := balance_of_max_pair (a := a) (b := b) (leaf := leaf) (r := r)
    hD (fun i j => h (i,j) (mem_univ _))
  exact ⟨a,b,s,p,hp⟩

namespace Balanced

variable (h : Balanced D leaf r a b s p)

include h in
theorem on_segment : p (leaf a) + p (leaf b) = pdist D (leaf a) (leaf b) := by
  have := h.score
  unfold pairScore at this
  rw [h.at_left,h.at_right]
  linarith

include h in
theorem distinct (hself : ∀ i, ∃ j k, pairScore D leaf r i i < pairScore D leaf r j k) :
    a ≠ b := by
  rintro rfl
  obtain ⟨j,k,hk⟩ := hself a
  exact hk.not_ge ((h.maximal j k).trans_eq h.score.symm)

include h in
theorem optimal {q : V → ℝ} (hq : DistanceVector D q) {t : ℝ}
    (ht : ∀ i, q (leaf i) - r i ≤ t) : s ≤ t := by
  linarith [h.on_segment,h.at_left,h.at_right,hq.lower (leaf a) (leaf b),ht a,ht b]

include h in
/-- The balanced vector has the smallest possible coordinates among
all optimal one-point pseudometric extensions. -/
theorem least {q : V → ℝ} (hq : DistanceVector D q)
    (ht : ∀ i, q (leaf i) - r i ≤ s) (x : V) : p x ≤ q x := by
  rw [h.formula]
  exact max_le (by linarith [hq.lower x (leaf a),ht a]) (by linarith [hq.lower x (leaf b),ht b])

include h in
theorem unique {c d : J} {t : ℝ} {q : V → ℝ} (h' : Balanced D leaf r c d t q) :
    s = t ∧ p = q := by
  have he := le_antisymm (h.optimal h'.vector h'.bounded) (h'.optimal h.vector h.bounded)
  subst t
  exact ⟨rfl,funext fun x => le_antisymm (h.least h'.vector h'.bounded x)
    (h'.least h.vector h.bounded x)⟩

include h in
theorem envelope_le (x : V) (j : J) : pdist D x (leaf j) - r j - s ≤ p x := by
  linarith [h.vector.lower x (leaf j),h.bounded j]

include h in
theorem envelope_eq (x : V) : ∃ j, pdist D x (leaf j) - r j - s = p x := by
  rw [h.formula]
  rcases max_choice (pdist D x (leaf a) - r a - s) (pdist D x (leaf b) - r b - s) with he|he
  · exact ⟨a,he.symm⟩
  · exact ⟨b,he.symm⟩

end Balanced

end KiwiLean.R412
