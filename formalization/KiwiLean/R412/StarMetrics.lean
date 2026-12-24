import KiwiLean.R412.ChartMetric

/-!
# R412 §§4–5: the star axioms follow from the finite arrays

Summing the short-edge coordinates at a cluster gives one pseudometric.
Each incident long link has its own pseudometric, common to its two
orientations. Its same-side gate values agree by endpoint substitution.
All local chart inequalities are proved from these data. In particular,
a turn cannot increase cost: on the entering side the other link pays
for the exit displacement, and conversely.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412

variable {X B L I : Type*} {A : Atlas X B L}

/-- An array on a support may be pulled back to all vertices using any
retraction to that support. Only its supported values are read. -/
structure StarData (A : Atlas X B L) where
  short : B → PseudoMetricSpace X
  edge : L → PseudoMetricSpace X
  reverse : ∀ e x y, pdist (edge (A.rev e)) x y = pdist (edge e) x y
  flat : ∀ e f, A.graph.src e = A.graph.src f →
    pdist (edge e) (A.gate e) (A.gate f) = 0

namespace StarData

variable (S : StarData A)

/-- A cluster plus any selected subset of outgoing links. -/
@[instance_reducible] def partialStar (c : B) (E : Finset L) : PseudoMetricSpace X where
  dist x y := pdist (S.short c) x y + ∑ e ∈ E, pdist (S.edge e) x y
  dist_self x := by simp
  dist_comm x y := by
    exact congrArg₂ (· + ·) (pdist_sym _ x y) (sum_congr rfl fun e _ => pdist_sym (S.edge e) x y)
  dist_triangle x y z := by
    have hh := sum_le_sum (s := E) fun e _ => pdist_tri (S.edge e) x y z
    rw [sum_add_distrib] at hh
    change pdist (S.short c) x z + _ ≤ pdist (S.short c) x y + _ + (pdist (S.short c) y z + _)
    linarith [pdist_tri (S.short c) x y z]

theorem partial_dist (c : B) (E : Finset L) (x y : X) :
    pdist (S.partialStar c E) x y =
      pdist (S.short c) x y + ∑ e ∈ E, pdist (S.edge e) x y := rfl

variable [Fintype L] [DecidableEq L]

def outgoing (A : Atlas X B L) (c : B) := univ.filter fun e => A.graph.src e = c

@[instance_reducible] def home (c : B) := S.partialStar c (outgoing A c)

@[instance_reducible] def other (e : L) :=
  S.partialStar (A.graph.src e) ((outgoing A (A.graph.src e)).erase e)

theorem split (e : L) (x y : X) :
    pdist (S.home (A.graph.src e)) x y =
      pdist (S.other e) x y + pdist (S.edge e) x y := by
  unfold home other
  rw [partial_dist,partial_dist,add_assoc,sum_erase_add _ _ (by simp [outgoing])]

omit [DecidableEq L] in
/-- At the endpoint approached from a different branch every incident
link is at its own near-side value. Thus only the short-tree part of
the turn can contribute. -/
theorem gate_dist {e f : L} {c : B} (he : A.graph.src e = c) (hf : A.graph.src f = c) :
    pdist (S.home c) (A.gate e) (A.gate f) = pdist (S.short c) (A.gate e) (A.gate f) := by
  unfold home
  rw [partial_dist]
  suffices hh : ∑ g ∈ outgoing A c, pdist (S.edge g) (A.gate e) (A.gate f) = 0 by
    rw [hh,add_zero]
  refine sum_eq_zero ?_
  intro g hg
  have hg' := (mem_filter.mp hg).2
  have h₁ := S.flat g e (hg'.trans he.symm)
  have h₂ := S.flat g f (hg'.trans hf.symm)
  have ht := pdist_tri (S.edge g) (A.gate e) (A.gate g) (A.gate f)
  rw [pdist_sym _ (A.gate e) (A.gate g),h₁,h₂] at ht
  exact le_antisymm (ht.trans (by simp)) (pdist_nn _ _ _)

def tail (e : L) (x : X) := pdist (S.other e) x (A.gate e)

theorem tail_lower {e f : L} (hs : A.graph.src f = A.graph.src e) (hne : f ≠ e)
    (x : X) : pdist (S.short (A.graph.src e)) x (A.gate e) +
      pdist (S.edge f) x (A.gate f) ≤ S.tail e x := by
  have hf : f ∈ (outgoing A (A.graph.src e)).erase e :=
    mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have ht := pdist_tri (S.edge f) x (A.gate e) (A.gate f)
  rw [pdist_sym _ (A.gate e) (A.gate f),S.flat f e hs,add_zero] at ht
  unfold tail other
  rw [partial_dist]
  exact add_le_add_right (ht.trans (single_le_sum
    (f := fun g => pdist (S.edge g) x (A.gate e)) (fun _ _ => pdist_nn _ _ _) hf)) _

/-- All other coordinates terminate at a gate; the crossing coordinate
itself is compared directly, not via either endpoint. -/
def hop (e : L) (x y : X) :=
  S.tail e x + pdist (S.edge e) x y + S.tail (A.rev e) y

theorem hop_nn (e : L) (x y : X) : 0 ≤ S.hop e x y :=
  add_nonneg (add_nonneg (pdist_nn _ _ _) (pdist_nn _ _ _)) (pdist_nn _ _ _)

theorem hop_rev (e : L) (x y : X) : S.hop e x y = S.hop (A.rev e) y x := by
  unfold hop
  rw [A.rev_rev,S.reverse,pdist_sym _ y x]
  ring

theorem hop_left (e : L) (x y z : X) :
    S.hop e x z ≤ pdist (S.home (A.graph.src e)) x y + S.hop e y z := by
  rw [S.split e]
  unfold hop tail
  linarith [pdist_tri (S.edge e) x y z,pdist_tri (S.other e) x y (A.gate e)]

theorem hop_right (e : L) (x y z : X) :
    S.hop e x z ≤ S.hop e x y + pdist (S.home (A.graph.dst e)) y z := by
  rw [S.hop_rev e x z,S.hop_rev e x y,← A.src_rev e,pdist_sym _ y z,add_comm]
  exact S.hop_left _ _ _ _

theorem hop_cancel (e : L) (x y z : X) :
    pdist (S.home (A.graph.src e)) x z ≤ S.hop e x y + S.hop (A.rev e) y z := by
  rw [S.split e,S.hop_rev (A.rev e),A.rev_rev]
  have h₁ := pdist_tri (S.other e) x (A.gate e) z
  have h₂ := pdist_tri (S.edge e) x y z
  rw [pdist_sym _ (A.gate e) z] at h₁
  rw [pdist_sym _ y z] at h₂
  unfold hop tail
  linarith [pdist_nn (S.other (A.rev e)) y (A.gate (A.rev e))]

theorem hop_turn (e f : L) (h : A.graph.next e f) (x y z : X) :
    S.hop e x (A.head e) + pdist (S.home (A.graph.dst e)) (A.head e) (A.gate f) +
      S.hop f (A.gate f) z ≤ S.hop e x y + S.hop f y z := by
  have he : f ≠ A.rev e := by
    intro he
    exact h.2 (by rw [he,A.dst_rev])
  have hs : A.graph.src f = A.graph.src (A.rev e) := h.1.symm.trans (A.src_rev e).symm
  have h₁ := S.tail_lower hs he y
  have h₂ := S.tail_lower hs.symm he.symm y
  rw [A.src_rev] at h₁
  rw [← h.1,S.reverse] at h₂
  have h₃ := pdist_tri (S.short (A.graph.dst e)) (A.gate (A.rev e)) y (A.gate f)
  rw [pdist_sym _ (A.gate (A.rev e)) y] at h₃
  have h₄ := pdist_tri (S.edge e) x y (A.gate (A.rev e))
  have h₅ := pdist_tri (S.edge f) (A.gate f) y z
  rw [pdist_sym _ (A.gate f) y] at h₅
  have hz (g : L) : S.tail g (A.gate g) = 0 := pdist_zero _ _
  unfold hop Atlas.head
  rw [hz,hz,S.gate_dist (A.src_rev e) h.1.symm]
  linarith

def localMetric : LocalMetric A :=
  ⟨S.home,S.hop,S.hop_nn,S.hop_rev,S.hop_left,S.hop_right,S.hop_cancel,S.hop_turn⟩

end StarData

/-- From edge arrays, directly: the finite list yields a pseudometric
and one witnessing route for every ordered pair. There is no assumption
of a global lift pseudometric or a separate chart-realization oracle. -/
theorem star_quotient [Fintype L] [DecidableEq L] [Fintype I] [Nonempty I]
    (S : I → StarData A) (hc : ∀ x y, ∃ p, A.path x y p) :
    ∃ (Q : PseudoMetricSpace X) (best : X → X → Route L),
      (∀ x y, best x y ∈ Route.candidates L ∧ A.path x y (best x y) ∧
        pdist Q x y = commonMax (fun i => (S i).localMetric.chart) x y (best x y) ∧
        ∀ i, (S i).localMetric.chart.cost x y (best x y) ≤ pdist Q x y) ∧
      ∀ x y p, A.path x y p →
        pdist Q x y ≤ commonMax (fun i => (S i).localMetric.chart) x y p := by
  obtain ⟨Q,best,h,hm,_⟩ := chart_min_pseudometric (fun i => (S i).localMetric) hc
  exact ⟨Q,best,h,hm⟩

end KiwiLean.R412
