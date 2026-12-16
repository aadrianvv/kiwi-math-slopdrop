import KiwiLean.R412.AverageCharge

/-!
# R412: the partial star invariant

Core distances and internal core stretch keep the stronger child
budget throughout the entire peeling process. A newly attached cone
needs only one bridge back to the core. No chain of previous bridges
enters the radius estimate.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Stretch.Cone

variable {X J : Type*} {G : SimpleGraph X} {o z y : X} {A U V : Finset X}
  {k h R d t i s : ℕ} [Fintype J] {E : Edges G J}

def Built (E : Edges G J) (k h : ℕ) (A U : Finset X) (o : X) (t R : ℕ) : Prop :=
  ∃ P, Fit G (A ∪ U) o P ∧
    (∀ x ∈ A, k * P.dist x o ≤ (k+h)*t) ∧
    (∀ x ∈ U, k * P.dist x o ≤ (k+(h+1))*R) ∧
    stretch E P A ≤ charge k h * volume E A ∧
    stretch E P U ≤ charge k (h+1) * volume E U

lemma Good.start (R : ℕ) (H : Good E k h A o t) : Built E k h A ∅ o t R := by
  obtain ⟨P,hP,hp,ha⟩ := H
  exact ⟨P,by simpa using hP,hp,by simp,ha,by simp [stretch]⟩

lemma Built.attach (T : Scale k R d) (hk : h+1 ≤ k)
    (hu : Disjoint A U) (hv : V ⊆ U) (hy : y ∈ A) (ha : G.Adj z y)
    (hi : i < k*d) (hs : t+1+s = R+2*i)
    (hb : d * boundary E U V ≤ volume E V)
    (H : Built E k h A (U \ V) o t R) (C : Good E k h V z s) :
    Built E k h A U o t R := by
  obtain ⟨P,hP,hc,hp,hA,hU⟩ := H
  obtain ⟨Q,hQ,hq,hV⟩ := C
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
  refine ⟨W,hfit,fun x hx => (hd' _ (mem_union_left _ hx)).trans (hc x hx),hr,?_,?_⟩
  · exact (stretch_mono E (glue_left ..) (fun x hx y hy =>
      hP.pair x (mem_union_left _ hx) y (mem_union_left _ hy))).trans hA
  refine charge_split E T hk (fun x hx => hfit.reach x (mem_union_right _ hx)) hr hv hb ?_ ?_
  · exact (stretch_mono E (glue_right ..) hQ.pair).trans hV
  exact (stretch_mono E (glue_left ..) (fun x hx y hy =>
    hP.pair x (mem_union_right _ hx) y (mem_union_right _ hy))).trans hU

#print axioms Built.attach
end KiwiLean.R412.Stretch.Cone
