import KiwiLean.R412.ConePlan

/-! # R412: certifying the exact sequence of outer removals -/

set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset SimpleGraph
open scoped Classical
namespace KiwiLean.R412.Stretch.Cone.Run

variable {X J : Type*} [dx : DecidableEq X] [Fintype X] [Fintype J] {G : SimpleGraph X}
  {g : Adj X} {v : List X} {o : X} {S U : Finset X} {R t k h d n : ℕ}
  (E : Edges G J)

theorem sweep_spec (H : Represents g G) (hv : ∀ i, i ∈ v) (sub : Solver X)
    (T : Scale k R d) (hk : h+1 ≤ k) (hj : 2*Fintype.card J+1 < 2^k)
    (ih : ∀ {V : Finset X} {z : X} {s : ℕ}, ∀ L : Layer G V z s, 4*s ≤ 3*R →
      Done E k h V z s (sub V z s L.rank))
    (L : Layer G S o R) (ht : R/2 ≤ t) (ht' : 4*t ≤ 3*R)
    (hq : L.Remainder t U) (hn : U.card ≤ n) :
    Partial E k h (L.core t) U o t R
      (sweep g v E.src E.dst k sub (L.core t) o L.rank R t d n U) := by
  cases Subsingleton.elim (fun a b : X => Classical.propDecidable (a = b)) dx
  induction n generalizing U with
  | zero =>
    have hu : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    subst U
    exact (ih (L.inner t) ht').start R
  | succ n tail =>
    rw [sweep]
    split
    · next hu =>
      let z := tip g v U o L.rank t (L.core t)
      let y := link g v (L.core t) z
      have hh : z ∈ U ∧ L.rank z = t+1 ∧ y ∈ L.core t ∧ G.Adj z y :=
        bridge_spec H hv hq hu
      obtain ⟨hz,he,hy,ha⟩ := hh
      let i := sparse E.src E.dst U k d (cone g U z L.rank)
      have hi' : i < k*d ∧ d * boundary E U (L.wedge U z i) ≤ volume E (L.wedge U z i) := by
        unfold i
        rw [cone_eq H L]
        exact sparse_ok E (hq.sparse_wedge E hj T.steps z)
      obtain ⟨hi,hb⟩ := hi'
      have hs : t+1+(R+2*i-L.rank z) = R+2*i := by
        have := L.cap z (hq.subset hz)
        omega
      have hw := L.wedge_sub U z i
      have hn' := card_lt_card (sdiff_ssubset hw (show (L.wedge U z i).Nonempty from
        ⟨z,L.seed hz i⟩))
      have ht₀ := tail (hq.peel z i) (by omega)
      have ht₁ := ih (hq.child hz i) (T.child_small hi ht hs)
      have heq : cone g U z L.rank i = L.wedge U z i := congrFun (cone_eq H L U z) i
      change Partial E k h (L.core t) U o t R (.join
        (sweep g v E.src E.dst k sub (L.core t) o L.rank R t d n (U \ cone g U z L.rank i))
        (sub (cone g U z L.rank i) z (R+2*i-L.rank z) (rank (restrict g U) z)) y z)
      rw [heq,show rank (restrict g U) z = (hq.child hz i).rank from
        funext fun a => (H.portion_ok U).dist_eq a z]
      exact ht₀.attach T hk hq.disjoint hw hy ha hi hs hb ht₁
    next hu =>
      have he : U = ∅ := not_nonempty_iff_eq_empty.mp hu
      subst U
      exact (ih (L.inner t) ht').start R

#print axioms sweep_spec
end KiwiLean.R412.Stretch.Cone.Run
