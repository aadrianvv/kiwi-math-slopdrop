import KiwiLean.R412.ConeDemand

/-!
# R412: the demand guarantee for the actual integer computation

Clearing the denominator reduces the proof to integer inequalities.
The copy counts dominate the normalized demands and their sum is
at most twice the number of edge names. No weight expansion proportional
to the possibly exponential unnormalized demand takes place.
-/

set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Stretch.Cone.Run
open Perturbation Routing

variable {X J : Type*} [Fintype J] [Nonempty J] {G : SimpleGraph X} (E : Edges G J)
    {w : J → ℕ}

lemma transfer {u : J → ℕ} {B : ℕ} (hw : ∀ j, 0 < w j)
    (hu : (∑ j, amount w j * u j) ≤ Fintype.card (Demands w) * B) :
    (∑ j, w j * u j) ≤ (∑ j, w j)*(2*B) := by
  let m := Fintype.card J
  let z := ∑ j, w j
  have hm : 0 < m := Fintype.card_pos
  have hz : 0 < z := sum_pos (fun i _ => hw i) univ_nonempty
  have hc : Fintype.card (Demands w) ≤ 2*m := fresh_bound hw
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ ≤ z * ∑ j, amount w j * u j := by
      rw [mul_sum,mul_sum]
      refine sum_le_sum (fun j _ => ?_)
      rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ hz).le
    _ ≤ z * ((2*m)*B) := Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_right _ hc))
    _ = m * ((∑ j, w j)*(2*B)) := by unfold z; ring

variable [Fintype X] [DecidableEq X] {g : Adj X} {v : List X} {o : X}

theorem weighted (H : Represents g G) (hv : ∀ i, i ∈ v) (hg : G.Connected)
    (hn : 2 ≤ Fintype.card X) (hm : Fintype.card J ≤ Fintype.card X^2) (o : X) :
    Weighted E (fun w => (picker g v E.src E.dst o w).graph)
      (2*(55296 * (levels (Fintype.card X):ℝ)^3)) := by
  refine ⟨by positivity,fun w hw => (oracle_tree o E H hv hg hn hm hw).2.1,
    fun w hw => (oracle_tree o E H hv hg hn hm hw).1,?_⟩
  intro w hw
  have he := (oracle_tree o E H hv hg hn hm hw).2.2.2
  have ht := transfer (u := fun j =>
    (picker g v E.src E.dst o w).graph.dist (E.src j) (E.dst j)) hw he
  unfold costs
  exact_mod_cast ht

theorem oracle_list (H : Represents g G) (hv : ∀ i, i ∈ v) (hg : G.Connected)
    (hn : 2 ≤ Fintype.card X) (hm : Fintype.card J ≤ Fintype.card X^2) (o : X) :
    TreeList G (trees E (fun w => (picker g v E.src E.dst o w).graph) (Fintype.card X^2))
      (allowance 55296 3 (Fintype.card X)) := by
  have he := ((weighted E H hv hg hn hm o).quadratic hg).1
  rw [show 2*(2*(55296*(levels (Fintype.card X):ℝ)^3)) =
    4*((55296:ℕ)*(levels (Fintype.card X):ℝ)^3) by norm_num; ring] at he
  exact he.enlarge (allowance_bound hn Fintype.card_pos hm)

#print axioms weighted
#print axioms oracle_list
end KiwiLean.R412.Stretch.Cone.Run
