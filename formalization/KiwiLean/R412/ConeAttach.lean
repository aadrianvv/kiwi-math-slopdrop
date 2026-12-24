import KiwiLean.R412.ConeBfs
import KiwiLean.R412.AveragePeel

/-!
# R412: the proof invariant strengthened with an actual output

This refines the existential charge argument: we now certify the
specific result record, including the number of calls to the core
and outer-layer operations. One bridge consumes at least one vertex.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
namespace KiwiLean.R412.Stretch.Cone.Run

variable {X J : Type*} {G : SimpleGraph X} {o z y : X} {A U V S : Finset X}
    {k h R d t i s : ℕ} [Fintype J] {E : Edges G J} {a b : Result X}

structure Done (E : Edges G J) (k h : ℕ) (S : Finset X) (o : X) (R : ℕ)
    (a : Result X) : Prop where
  fit : Fit G S o a.graph
  depth : ∀ x ∈ S, k * a.graph.dist x o ≤ (k+h)*R
  cost : stretch E a.graph S ≤ charge k h * volume E S
  steps : a.steps ≤ (2*h+2)*S.card

structure Partial (E : Edges G J) (k h : ℕ) (A U : Finset X) (o : X) (t R : ℕ)
    (a : Result X) : Prop where
  fit : Fit G (A ∪ U) o a.graph
  core : ∀ x ∈ A, k * a.graph.dist x o ≤ (k+h)*t
  depth : ∀ x ∈ U, k * a.graph.dist x o ≤ (k+(h+1))*R
  inside : stretch E a.graph A ≤ charge k h * volume E A
  outside : stretch E a.graph U ≤ charge k (h+1) * volume E U
  steps : a.steps ≤ (2*h+2)*A.card + (2*h+3)*U.card

lemma Done.start (R : ℕ) (H : Done E k h A o t a) : Partial E k h A ∅ o t R a :=
  ⟨by simpa using H.fit,H.depth,by simp,H.cost,by simp [stretch],by simpa using H.steps⟩

omit [Fintype J] in
lemma attach_steps (hv : V ⊆ U) (hne : z ∈ V)
    (ha : a.steps ≤ (2*h+2)*A.card + (2*h+3)*(U \ V).card)
    (hb : b.steps ≤ (2*h+2)*V.card) :
    (Result.join a b y z).steps ≤ (2*h+2)*A.card + (2*h+3)*U.card := by
  have he : U.card = (U \ V).card + V.card := by
    rw [card_sdiff_of_subset hv,Nat.sub_add_cancel (card_le_card hv)]
  conv_rhs => rw [he,mul_add]
  have hw : (2*h+3)*V.card = (2*h+2)*V.card + V.card := Nat.succ_mul ..
  have hn := card_pos.mpr (show V.Nonempty from ⟨_,hne⟩)
  rw [Result.steps]
  omega

lemma Partial.attach (T : Scale k R d) (hk : h+1 ≤ k)
    (hu : Disjoint A U) (hv : V ⊆ U) (hy : y ∈ A) (ha : G.Adj z y)
    (hi : i < k*d) (hs : t+1+s = R+2*i)
    (hb : d * boundary E U V ≤ volume E V)
    (H : Partial E k h A (U \ V) o t R a) (C : Done E k h V z s b) :
    Partial E k h A U o t R (.join a b y z) := by
  have hP := H.fit
  have hQ := C.fit
  let P := a.graph
  let Q := b.graph
  have hc := H.core
  have hp := H.depth
  have hq := C.depth
  have hd : Disjoint (A ∪ (U \ V)) V :=
    disjoint_union_left.mpr ⟨hu.mono_right hv,disjoint_sdiff.symm⟩
  have hy' : y ∈ A ∪ (U \ V) := mem_union_left _ hy
  have hfit := hP.join hQ hd hy' ha
  rw [Finset.union_assoc,union_comm (U \ V),union_sdiff_of_subset hv] at hfit
  let W := glue P Q y z
  have hd' (x : X) (hx : x ∈ A ∪ (U \ V)) : k * W.dist x o ≤ k * P.dist x o :=
    Nat.mul_le_mul_left k ((hP.reach x hx).dist_anti (glue_left ..))
  have hr (x : X) (hx : x ∈ U) : k * W.dist x o ≤ (k+(h+1))*R := by
    by_cases hw : x ∈ V
    · calc
        _ ≤ k * (Q.dist x z + 1 + P.dist y o) :=
          Nat.mul_le_mul_left k (hP.glue_dist hQ hy' ha hw)
        _ = k * Q.dist x z + k + k * P.dist y o := by rw [mul_add,mul_add,mul_one]
        _ ≤ (k+h)*s + k + (k+h)*t :=
          Nat.add_le_add (Nat.add_le_add_right (hq _ hw) k) (hc y hy)
        _ ≤ _ := T.join_radius hk hi hs
    have hu' := mem_sdiff.mpr ⟨hx,hw⟩
    exact (hd' _ (mem_union_right _ hu')).trans (hp x hu')
  refine ⟨hfit,fun x hx => (hd' _ (mem_union_left _ hx)).trans (hc x hx),hr,?_,?_,
    attach_steps hv hQ.root H.steps C.steps⟩
  · exact (stretch_mono E (glue_left ..) (fun x hx y hy =>
      hP.pair x (mem_union_left _ hx) y (mem_union_left _ hy))).trans H.inside
  refine charge_split E T hk (fun x hx => hfit.reach x (mem_union_right _ hx)) hr hv hb ?_ ?_
  · exact (stretch_mono E (glue_right ..) hQ.pair).trans C.cost
  exact (stretch_mono E (glue_left ..) (fun x hx y hy =>
    hP.pair x (mem_union_right _ hx) y (mem_union_right _ hy))).trans H.outside

#print axioms Partial.attach
end KiwiLean.R412.Stretch.Cone.Run
