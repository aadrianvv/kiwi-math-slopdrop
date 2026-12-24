import KiwiLean.R412.ConeSolve

/-!
# R412: the executable integer-demand subroutine

One index per incidence copy is enough; the cone solver never
requires a bijective edge enumeration. The bounded-size repeated
table replaces the intermediate subdivision graph. Multiplicities
are calculated by integer arithmetic.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset SimpleGraph
namespace KiwiLean.R412.Stretch.Cone.Run
open Perturbation Routing

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] {G : SimpleGraph X}
    (g : Adj X) (v : List X) (src dst : J → X) (o : X)

def depth (n : ℕ) := 6*Nat.clog 2 (2*n)

def amount (w : J → ℕ) (j : J) := Fintype.card J * w j / (∑ i, w i) + 1

abbrev Demands (w : J → ℕ) := Σ j : J, Fin (amount w j)

def picker (w : J → ℕ) :=
  let n := Fintype.card X
  plan g v (fun z : Demands w => src z.1) (fun z => dst z.1)
    (depth n) (depth n) univ o n (rank g o)

variable {g v} (E : Edges G J)

def repeated (w : J → ℕ) : Edges G (Demands w) where
  src z := E.src z.1
  dst z := E.dst z.1
  adj z := E.adj z.1
  covers x y ha := by
    obtain ⟨j,hj⟩ := E.covers x y ha
    exact ⟨⟨j,⟨0,Nat.succ_pos _⟩⟩,hj⟩

omit [DecidableEq X] in
lemma repeated_sum (w : J → ℕ) (Q : SimpleGraph X) :
    (∑ j, amount w j * Q.dist (E.src j) (E.dst j)) =
      stretch (repeated E w) Q univ := by
  simp only [stretch,mem_univ,and_self,ite_true]
  rw [Fintype.sum_sigma]
  simp only [repeated,sum_const,card_univ,smul_eq_mul,Fintype.card_fin]

variable [Nonempty J] {w : J → ℕ}

theorem oracle_tree (H : Represents g G) (hv : ∀ i, i ∈ v) (hg : G.Connected)
    (hn : 2 ≤ Fintype.card X) (hm : Fintype.card J ≤ Fintype.card X^2)
    (hw : ∀ j, 0 < w j) :
    let a := picker g v E.src E.dst o w
    let l := levels (Fintype.card X)
    a.graph ≤ G ∧ a.graph.IsTree ∧
    a.steps ≤ (2*(6*l)+2)*Fintype.card X ∧
    (∑ j, amount w j * a.graph.dist (E.src j) (E.dst j)) ≤
      Fintype.card (Demands w) * (55296*l^3) := by
  intro a l
  have hc : Fintype.card (Demands w) ≤ 2*Fintype.card J := fresh_bound hw
  have hl : 0 < l := Nat.clog_pos (by decide) (by omega)
  have he : Done (repeated E w) (6*l) (6*l) univ o (Fintype.card X) a := by
    have hh := plan_spec (repeated E w) H hv (k := 6*l) (h := 6*l)
      (by positivity) (volume_depth hn hm (by omega)) le_rfl (initial hg o)
      (radius_depth hm (Nat.le_add_right ..))
    have hr : (initial hg o).rank = rank g o := funext fun x => (H.dist_eq x o).symm
    rw [hr] at hh
    exact hh
  refine ⟨he.fit.sub,he.fit.tree,by simpa using he.steps,?_⟩
  rw [repeated_sum E]
  calc
    _ ≤ _ := he.cost
    _ ≤ charge (6*l) (6*l)*(2*Fintype.card (Demands w)) :=
      Nat.mul_le_mul_left _ (volume_le _ _)
    _ = Fintype.card (Demands w)*(charge (6*l) (6*l)*2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (charge_limit hl)

#print axioms oracle_tree
end KiwiLean.R412.Stretch.Cone.Run
