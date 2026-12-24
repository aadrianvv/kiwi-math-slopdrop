import KiwiLean.R412.ActualSigns
import KiwiLean.R412.ClusterLabels
import KiwiLean.R412.TagScan

/-!
# R412: the atlas recovered from a single seed

For integral D, on any complete list of guessed seam tests,
one seed colour suffices on the actual augmented graph. Every
oriented port has the prescribed tag. Adjacent graph vertices
stand in a common cluster or in the two uniquely determined
incident clusters of the observed seam.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {C : Type*} {S : Finset E} {J : ℝ} {R : H.Readout O p F D}

namespace Shades

variable (A : H.Shades S C) (M : ∀ l : Long S, R.Marks l.val J)

variable {h i : ℕ} {T : Host Z E}
  {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  (W : Posts.Owners M B)

def gate (H : Diagram V E) (w : E → ℝ) (S : Finset E) (X : Type*) :
    Tripling.Dir (Long S) → X ⊕ H.Pegs w S :=
  fun l => .inr (H.port w S l)

variable {tag : X ⊕ H.Pegs O.length S → Tripling.Cluster C (Long S)}

theorem port_tag (ht : ∀ a, tag (.inr a) = A.peg a) (l : Tripling.Dir (Long S)) :
    tag (gate H O.length S X l) = (Tripling.links A.links).src l :=
  (ht _).trans (A.port l)

def atlas (ht : ∀ a, tag (.inr a) = A.peg a) :=
  Tripling.atlas A.links tag (gate H O.length S X) (A.port_tag ht)

theorem one_step (ht : ∀ a, tag (.inr a) = A.peg a) (ht' : (A.tests M).Passes W.source D tag)
    {u v} (h : W.source.Adj u v) :
    (A.atlas ht).path u v .stay ∨ ∃! l, (A.atlas ht).path u v (.single l) :=
  Tripling.graph_step A.links (mark := (A.tests M).mark)
    (probe := (A.tests M).probe) (A.port_tag ht) ht' h

theorem seed [Fintype X] [Fintype V] [Fintype E] (hc : H.Whole)
    (n : ℕ) (hn : (n:ℝ) = D) (hd : 1 ≤ D)
    (l : List (Tripling.Seam (Long S))) (hl : ∀ k, k ∈ l)
    (a : X ⊕ H.Pegs O.length S) :
    ∃ w : ∀ v, W.source.Walk a v, (∀ v, (w v).length < Fintype.card (X ⊕ H.Pegs O.length S)) ∧
    ∃ c : Tripling.Cluster C (Long S),
      let t := fun v => (A.tests M).label W.source.dist n l (w v) c
      (A.tests M).Passes W.source D t ∧
      (∀ y, (∀ s, 10*D < gd W.source ((A.tests M).mark s) y) → t y = A.table M y) ∧
      (∀ s y, (A.tests M).collar W.source D s y →
        t y = (A.tests M).sides s ((A.tests M).sign W.source s y)) ∧
      ∃ ht : ∀ q, t (.inr q) = A.peg q, ∀ u v, W.source.Adj u v →
        (A.atlas ht).path u v .stay ∨ ∃! d, (A.atlas ht).path u v (.single d) := by
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := A.recovered M W hc hd
  obtain ⟨w,hw,hg⟩ := (A.tests M).scan_exhaustive W.connected n hl a
  obtain ⟨c,he⟩ := hg t (by rwa [hn])
  refine ⟨w,hw,c,?_⟩
  subst t
  exact ⟨ht,h₂,h₃,h₁,fun _ _ h => A.one_step M W h₁ ht h⟩

end Shades
end Diagram
end KiwiLean.R412.Routing
