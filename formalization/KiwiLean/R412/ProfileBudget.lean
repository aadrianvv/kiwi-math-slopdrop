import KiwiLean.R412.Enlargement

/-!
# R412: the complete profile and exceptional budgets

A label with several witnesses is assigned only once. The number
of exceptional groups ranges over all levels, both nets, and the
actual base edges, not over path choices or lifts. For profile
charges at a fixed level only both nets and the base edges remain.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump

variable {X I E : Type*} [Fintype E] {U : Finset I}

theorem assign {f : I → ℝ} {a : I → E → Prop} {B : ℝ} (hb : 0 ≤ B)
    (he : ∀ i ∈ U, ∃ t, a i t)
    (hg : ∀ t, ∀ V : Finset I, V ⊆ U → (∀ i ∈ V, a i t) → ∑ i ∈ V, f i ≤ B) :
    ∑ i ∈ U, f i ≤ Fintype.card E * B := by
  rcases U.eq_empty_or_nonempty with h0|hn
  · rw [h0,sum_empty]
    positivity
  obtain ⟨i,hi⟩ := hn
  obtain ⟨t,_⟩ := he i hi
  let : Nonempty E := ⟨t⟩
  choose! g hh using he
  exact group_sum (a := g) hb card_univ.le (fun _ _ => mem_univ _)
    (fun t _ V hv h => hg t V hv fun i h' => (h i h') ▸ hh i (hv h'))

theorem alternatives {f : I → ℝ} {A B : ℝ} {p q : I → Prop}
    (h : ∀ i ∈ U, p i ∨ q i)
    (hp : ∀ V : Finset I, V ⊆ U → (∀ i ∈ V, p i) → ∑ i ∈ V, f i ≤ A)
    (hq : ∀ V : Finset I, V ⊆ U → (∀ i ∈ V, q i) → ∑ i ∈ V, f i ≤ B) :
    ∑ i ∈ U, f i ≤ A+B := by
  rw [← sum_filter_add_sum_filter_not U p f]
  exact add_le_add (hp _ (filter_subset _ _) fun _ hi => (mem_filter.mp hi).2)
    (hq _ (filter_subset _ _) fun i hi => (h i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2)

namespace Charts

variable {M N m : ℕ} (Q : Charts X E)

abbrev Group (E : Type*) := E × Bool

def profileCost (b : ℝ) :=
  Fintype.card (Group E) * (18000000*Q.norm*b/Q.epsilon)

def exceptionCost (N : ℕ) :=
  Fintype.card (Fin (N+1) × Group E) * (200/Q.epsilon)

theorem profile_nn {b : ℝ} (hb : 1 ≤ b) : 0 ≤ Q.profileCost b := by
  have hn := Q.hn
  have he := Q.he
  unfold profileCost
  positivity

theorem exception_nn (N : ℕ) : 0 ≤ Q.exceptionCost N := by
  have he := Q.he
  unfold exceptionCost
  positivity

variable {Q} {C : Clock X I M N m} {W : History X M} {D : PseudoMetricSpace X}

theorem Valid.exceptional_all (V : Q.Valid C) (H : C.Input)
    (hu : U ⊆ C.labels.labels) (he : ∀ i ∈ U, Q.wraps C i) :
    ∑ i ∈ U, C.labels.mass i ≤ Q.exceptionCost N * C.K := by
  have hk := H.hk
  have hs := Q.he
  unfold exceptionCost
  rw [mul_assoc,div_mul_eq_mul_div]
  refine assign (a := fun i (t : Fin (N+1) × Group E) =>
    (Q.lane t.1 t.2.1 t.2.2).exceptional C.labels C.K i) (by positivity) ?_ ?_
  · intro i hi
    obtain ⟨j,hj,u,a,hw⟩ := he i hi
    exact ⟨(⟨j,Nat.lt_succ_of_le hj⟩,u,a),hw⟩
  · intro t Y hy hh
    exact (V.lanes t.1 (Nat.le_of_lt_succ t.1.isLt) t.2.1 t.2.2).exceptional_weight
      hk hs (hy.trans hu) hh

variable [Fintype X] [DecidableEq X] {j : ℕ} {r t : ℝ} {x : X} {S : Finset X}

theorem Coherent.profile_bound (L : Q.Coherent C W D) (V : Q.Valid C) (H : C.Input)
    (HW : C.Complete W) (hj : j ≤ N) (hr : 0 < r) (ht : r ≤ t)
    (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t)
    (hu : U ⊆ C.labels.labels) (hs : ∀ i ∈ U, C.labels.points i ⊆ S)
    (he : ∀ i ∈ U, C.profile_hit j r i) :
    ∑ i ∈ U, C.labels.mass i ≤ Q.profileCost C.b * C.K * t / r := by
  have hk := H.hk
  have hc := H.hb
  have hn := Q.hn
  have he' := Q.he
  have ht' := hr.trans_le ht
  have hball (y : X) (hy : y ∈ S) : pdist (C.profile j) x y ≤ 3*t :=
    ((C.level W j).controls (W.colors j) C.labels W.tower.fallback
      (Parameters.theta M C.b) C.threshold (C.s j) x y).2.1.trans
      ((HW.dominated hj x y).trans (hb y hy))
  unfold profileCost
  rw [mul_assoc,mul_assoc, mul_div_assoc]
  refine assign (a := fun i (p : Group E) => r ≤ (Q.lane j p.1 p.2).spread C.labels C.K i)
    (by positivity) ?_ ?_
  · intro i hi
    obtain ⟨u,a,hw⟩ := L.witness H (hu hi) hj hr (he i hi)
    exact ⟨(u,a),hw⟩
  · intro p Y hy hh
    rw [← mul_assoc _ C.K t]
    exact (V.lanes _ hj p.1 p.2).density hk hc he' hr ht hball (hy.trans hu)
      (fun i hi => hs i (hy hi)) hh

end Charts

end KiwiLean.R412.Bump
