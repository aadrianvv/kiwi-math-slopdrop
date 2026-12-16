import KiwiLean.R412.AssignmentBin
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.BigOperators

/-!
# R412: the balancing oracle is a finite rational test

At a fixed proposed pair evaluate the maximum test, its radius and
the two endpoint coordinates. Equality of the endpoint sum is
equivalent to being on the proposed edge. There is no search over
the continuum of distance vectors, including for zero-length edges.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Perturbation.Exact

structure Cuts (V F : Type*) where
  side : F → V → Bool
  u : F → V
  v : F → V
  cost : F → ℚ

namespace Cuts

variable {V F K : Type*} [Fintype F] (Q : Cuts V F) (o : V) (leaf : K → V)
    (g : F) (a b : K) (z : F → ℚ)

def distance (x y : V) := ∑ e, if Q.side e x = Q.side e y then (0:ℚ) else Q.cost e

def radius (i : K) := Q.distance o (leaf i) - 2*∑ e, if Q.side e (leaf i) then z e else 0

def pair (i j : K) := Q.distance (leaf i) (leaf j) - Q.radius o leaf z i - Q.radius o leaf z j

def point (x : V) :=
  let s := Q.pair o leaf z a b / 2
  max (Q.distance x (leaf a) - Q.radius o leaf z a - s)
    (Q.distance x (leaf b) - Q.radius o leaf z b - s)

def owns [Fintype K] : Bool :=
  decide ((∀ i j, Q.pair o leaf z i j ≤ Q.pair o leaf z a b) ∧
    Q.point o leaf a b z (Q.u g) + Q.point o leaf a b z (Q.v g) = Q.cost g)

structure Models (P : SplitTree V F) : Prop where
  side : Q.side = P.side
  u : Q.u = P.u
  v : Q.v = P.v
  cost : ∀ e, (Q.cost e:ℝ) = P.cost e

namespace Models
variable {Q} {P : SplitTree V F} (H : Q.Models P) {z} {w : F → ℝ} (hz : ∀ e, (z e:ℝ) = w e)

include H

theorem distance_eq (x y : V) : (Q.distance x y:ℝ) = pdist P.metric x y := by
  rw [distance,Rat.cast_sum,SplitTree.dist_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [H.side]
  change ((if P.side e x = P.side e y then (0:ℚ) else Q.cost e : ℚ):ℝ) =
    if P.side e x = P.side e y then 0 else P.cost e
  split
  · exact Rat.cast_zero
  exact H.cost e

include hz

theorem radius_eq (i : K) : (Q.radius o leaf z i:ℝ) = P.radii o leaf w i := by
  rw [radius,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum,
    H.side,H.distance_eq,SplitTree.radii,SplitTree.rootScore]
  congr 2
  refine sum_congr rfl fun e _ => ?_
  split
  · exact hz e
  exact Rat.cast_zero

theorem pair_eq (i j : K) :
    (Q.pair o leaf z i j:ℝ) = pairScore P.metric leaf (P.radii o leaf w) i j := by
  simp only [pair,pairScore,Rat.cast_sub,H.distance_eq,H.radius_eq o leaf hz]

theorem point_eq {s : ℝ} {p : V → ℝ}
    (h : Balanced P.metric leaf (P.radii o leaf w) a b s p) (x : V) :
    (Q.point o leaf a b z x:ℝ) = p x := by
  simp only [point,Rat.cast_max,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,H.distance_eq,
    H.pair_eq o leaf hz,H.radius_eq o leaf hz,h.score,h.formula x]
  rw [mul_div_cancel_left₀ s (by norm_num : (2:ℝ) ≠ 0)]

theorem owns_iff [Fintype K] :
    Q.owns o leaf g a b z = true ↔ P.assigned o leaf g a b w Set.univ := by
  rw [owns,decide_eq_true_iff]
  have hp (i j : K) : Q.pair o leaf z i j ≤ Q.pair o leaf z a b ↔
      pairScore P.metric leaf (P.radii o leaf w) i j ≤
        pairScore P.metric leaf (P.radii o leaf w) a b := by
    rw [← H.pair_eq o leaf hz,← H.pair_eq o leaf hz]
    exact_mod_cast Iff.rfl
  have he {s : ℝ} {p : V → ℝ} (h : Balanced P.metric leaf (P.radii o leaf w) a b s p) :
      Q.point o leaf a b z (Q.u g) + Q.point o leaf a b z (Q.v g) = Q.cost g ↔
        p (P.u g) + p (P.v g) = P.cost g := by
    rw [H.u,H.v,← H.point_eq o leaf a b hz h,← H.point_eq o leaf a b hz h,← H.cost g]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨s,p,h⟩ := balance_of_max_pair P.four_point
      (fun i j => (hp i j).mp (hl i j))
    exact ⟨s,p,h,(he h).mp hr,Set.mem_univ _⟩
  rintro ⟨s,p,h,ht,_⟩
  exact ⟨fun i j => (hp i j).mpr ((h.maximal i j).trans_eq h.score.symm),(he h).mpr ht⟩

#print axioms point_eq
#print axioms owns_iff
end Models
end Cuts
end KiwiLean.R412.Perturbation.Exact
