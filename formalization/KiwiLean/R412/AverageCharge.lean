import KiwiLean.R412.AverageBFS
import KiwiLean.R412.AverageBounds
import KiwiLean.R412.AverageMass

/-!
# R412: the recursive certificate and the local charging step

The volume of a child receives one fresh fee per incidence to pay for
the edges cut when that child was removed. The remainder has already
paid its own internal cuts. A sufficiently small piece instead uses an
exact shortest-path tree.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Stretch.Cone

variable {X J : Type*} {G Q : SimpleGraph X} {o : X} {S U A : Finset X} {k h R d : ℕ}
  [Fintype J] (E : Edges G J)

def Good (k h : ℕ) (S : Finset X) (o : X) (R : ℕ) : Prop :=
  ∃ Q, Fit G S o Q ∧ (∀ x ∈ S, k * Q.dist x o ≤ (k+h)*R) ∧
    stretch E Q S ≤ charge k h * volume E S

omit [Fintype J] in
lemma diameter (hk : 0 < k) (hh : h ≤ k) (hc : ∀ x ∈ S, Q.Reachable x o)
    (hr : ∀ x ∈ S, k * Q.dist x o ≤ (k+h)*R) :
    ∀ x ∈ S, ∀ y ∈ S, Q.dist x y ≤ 4*R := by
  have he (x : X) (hx : x ∈ S) : Q.dist x o ≤ 2*R := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ ≤ (k+h)*R := hr x hx
      _ ≤ (k*2)*R := Nat.mul_le_mul_right _ (by omega)
      _ = _ := Nat.mul_assoc ..
  intro x hx y hy
  have := (hc x hx).dist_triangle_left y
  rw [dist_comm (u := o) (v := y)] at this
  have := he x hx
  have := he y hy
  omega

lemma small (hk : 0 < k) (hh : h ≤ k) (L : Layer G S o R) (hr : R < block k) :
    Good E k h S o R := by
  obtain ⟨Q,hQ,hq⟩ := L.bfs
  have ht (x : X) (hx : x ∈ S) : k * Q.dist x o ≤ (k+h)*R :=
    Nat.mul_le_mul (Nat.le_add_right ..) ((hq x hx).trans (L.cap x hx))
  refine ⟨Q,hQ,ht,(stretch_le E (diameter hk hh hQ.reach ht)).trans ?_⟩
  apply Nat.mul_le_mul_right
  apply le_trans _ (fee_le_charge k h)
  rw [show fee k = 8*block k by unfold fee block; ring]
  omega

lemma charge_split (T : Scale k R d) (hk : h+1 ≤ k)
    (hc : ∀ x ∈ U, Q.Reachable x o) (hr : ∀ x ∈ U, k * Q.dist x o ≤ (k+(h+1))*R)
    (ha : A ⊆ U) (hb : d * boundary E U A ≤ volume E A)
    (ha' : stretch E Q A ≤ charge k h * volume E A)
    (hu' : stretch E Q (U \ A) ≤ charge k (h+1) * volume E (U \ A)) :
    stretch E Q U ≤ charge k (h+1) * volume E U := by
  have hv := volume_union E (disjoint_sdiff (s := A) (t := U))
  rw [union_sdiff_of_subset ha] at hv
  refine (stretch_split E (A := A) (diameter T.pos hk hc hr)).trans ?_
  have hsum : stretch E Q A + 4*R * boundary E U A ≤ charge k (h+1) * volume E A := by
    rw [next_charge,add_mul]
    exact Nat.add_le_add ha' (T.pay hb)
  rw [hv,mul_add,add_right_comm]
  exact Nat.add_le_add hsum hu'

#print axioms small
#print axioms charge_split
end KiwiLean.R412.Stretch.Cone
