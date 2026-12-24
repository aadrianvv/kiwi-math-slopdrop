import KiwiLean.R412.RationalRoutes
import KiwiLean.R412.JointChoice

/-!
# R412: the last joint minimization uses one route for all entries

Take the maximum over the directional and radial vector *inside*
the route minimization. A maximum of independently minimized prices
would not justify the common-route guarantee. The previous clock is
consulted only after this minimization.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact.Board
open Shifts.Exact

variable {X L E J B : Type*} [Fintype J] [Nonempty J] (Z : Board X L E)

def largest (d : J → E → X → X → ℚ) (b : ℚ) (p : Parts X E) :=
  univ.sup' univ_nonempty fun i => price p (d i) / b

def joint (d : J → E → X → X → ℚ) (b : ℚ) (old : X → X → ℚ) (x y : X) :=
  max (old x y) (if h : (Z.routes x y).Nonempty then
    (Z.routes x y).inf' h (fun p => largest d b (Z.parts x y p)) else 0)

variable {Z} {d : J → E → X → X → ℚ} {g : J → E → PseudoMetricSpace X}

lemma largest_eq (hd : ∀ i e, Scores (d i e) (g i e)) (b : ℚ) (p : Parts X E) :
    (largest d b p:ℝ) = univ.sup' univ_nonempty fun i => p.cost (g i)/(b:ℝ) := by
  refine sup_cast _ (fun i => ?_)
  rw [Rat.cast_div,price_eq _ (hd i)]

variable [Fintype L] [DecidableEq L] {A : Atlas X B L} {V : StarPlan A E}
    {old : X → X → ℚ} {P D : PseudoMetricSpace X}

theorem joint_eq (hr : Z.routes = A.choices) (hp : Z.parts = V.parts)
    (hd : ∀ i e, Scores (d i e) (g i e)) (ho : Scores old P) (b : ℚ)
    (hj : V.Joint g b P D) :
    Scores (Z.joint d b old) D := by
  classical
  intro x y
  obtain ⟨p,hp',hl,_⟩ := hj.best x y
  have hn : (A.choices x y).Nonempty := ⟨p,hp'⟩
  let f (q : Route L) := univ.sup' univ_nonempty (fun i => (V.parts x y q).cost (g i)/(b:ℝ))
  have he (q : Route L) : (largest d b (Z.parts x y q):ℝ) = f q := by
    rw [hp,largest_eq hd]
  rw [joint,hr,dite_eq_left hn,Rat.cast_max,ho,inf_cast hn he]
  apply le_antisymm
  · exact max_le (hj.dominates x y) ((inf'_le f hp').trans (sup'_le _ _ (fun i _ => hl i)))
  obtain ⟨q,hq,ht⟩ := (A.choices x y).exists_mem_eq_inf' hn f
  rw [ht]
  exact hj.upper x y q (mem_filter.mp hq).2 _ (le_max_left ..)
    (fun i => (le_sup' (fun k => (V.parts x y q).cost (g k)/(b:ℝ)) (mem_univ i)).trans
      (le_max_right ..))

#print axioms joint_eq
end KiwiLean.R412.Bump.Exact.Board
