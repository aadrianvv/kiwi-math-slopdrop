import KiwiLean.R412.GreedyPotential
import KiwiLean.R412.GreedyInsertion
import Mathlib.Data.List.ProdSigma

/-!
# R412: the executable factor-two order on each bin

At each step there are at most m² pairs for an m-vertex bin and
one insertion and deletion. The cost comparison uses the *same*
chosen ordering, not a second choice from a set of good orders.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset
namespace KiwiLean.R412.Routing.Greedy
open Markers

variable {X : Type*} [DecidableEq X] (d : X → X → ℕ)

def run : ℕ → List X → List X → List X
  | 0,l,_ => l
  | _+1,l,[] => l
  | _+1,[],r => r
  | k+1,x::l,y::r =>
    let p := least d (x,y) ((x::l).product (y::r))
    run k (place p.1 p.2 (x::l)) ((y::r).erase p.2)

def order : List X → List X
  | [] => []
  | x::r => run d r.length [x] r

variable {G : SimpleGraph X} (hc : G.Connected) {n : ℕ} (hn : ∀ x y, G.dist x y ≤ n)

include hc hn in
private theorem run_spec (k : ℕ) (l r : List X) (hl : l ≠ []) (hk : r.length ≤ k)
    (hu : (l ++ r).Nodup) {V : Finset X} (hv : (l ++ r).toFinset = V) :
    (run G.dist k l r).Perm (l ++ r) ∧
    variation G (run G.dist k l r) + 2*potential G V l.toFinset n ≤
      variation G l + 2*potential G V V n := by
  induction k generalizing l r with
  | zero =>
    have : r = [] := by simpa using hk
    subst r
    simp only [List.append_nil] at hv ⊢
    rw [run,hv]
    exact ⟨.refl _,le_rfl⟩
  | succ k ih =>
    cases r with
    | nil =>
      simp only [List.append_nil] at hv ⊢
      rw [run,hv]
      exact ⟨.refl _,le_rfl⟩
    | cons y r =>
      cases l with
      | nil => contradiction
      | cons x l =>
        let a := x::l
        let b := y::r
        let p := least G.dist (x,y) (a.product b)
        have hp : p ∈ (x,y)::a.product b ∧
            ∀ z ∈ (x,y)::a.product b, G.dist p.1 p.2 ≤ G.dist z.1 z.2 :=
          least_spec G.dist (x,y) (a.product b)
        have hmem : p.1 ∈ a ∧ p.2 ∈ b := by
          rcases List.mem_cons.mp hp.1 with h|h
          · simp [h,a,b]
          exact List.mem_product.mp h
        have hnew : p.2 ∉ a.toFinset := by
          intro h
          exact (List.nodup_append.mp hu).2.2 _ (List.mem_toFinset.mp h) _ hmem.2 rfl
        have hx : p.2 ∈ V := hv ▸ List.mem_toFinset.mpr (List.mem_append.mpr (.inr hmem.2))
        have hh := paid G V a.toFinset hx hnew (hn p.1 p.2) (by
          intro u hu v hv' hv''
          rw [← hv,List.mem_toFinset,List.mem_append] at hv'
          exact hp.2 (u,v) (List.mem_cons_of_mem _ (List.mem_product.mpr
            ⟨List.mem_toFinset.mp hu,hv'.resolve_left (fun h => hv'' (List.mem_toFinset.mpr h))⟩)))
        let a' := place p.1 p.2 a
        let b' := b.erase p.2
        have hm : a'.Perm (p.2::a) := place_perm _ _ _
        have he : (a' ++ b').Perm (a ++ b) :=
          (hm.append_right b').trans (List.perm_middle.symm.trans
            ((List.perm_cons_erase hmem.2).symm.append_left a))
        have hg : a' ≠ [] := List.ne_nil_of_mem (hm.mem_iff.mpr (List.mem_cons_self ..))
        have hb : b'.length ≤ k := by
          unfold b'
          rw [List.length_erase_of_mem hmem.2]
          change (y::r).length - 1 ≤ _
          omega
        obtain ⟨ho,ho'⟩ := ih a' b' hg hb (hu.perm he.symm)
          ((List.toFinset_eq_of_perm _ _ he).trans hv)
        rw [List.toFinset_eq_of_perm _ _ hm,List.toFinset_cons] at ho'
        have hv' : variation G a' ≤ variation G a + 2*gd G p.1 p.2 :=
          (place_cost hc _ _ a hmem.1).1
        rw [run]
        refine ⟨ho.trans he,?_⟩
        change variation G (run G.dist k a' b') + 2*potential G V a.toFinset n ≤
          variation G a + 2*potential G V V n
        unfold gd at hv'
        linarith

include hc in
theorem order_spec [Fintype X] (l : List X) (hl : l.Nodup) :
    (order G.dist l).Perm l ∧
      ∀ m : List X, m.Perm l → variation G (order G.dist l) ≤ 2*variation G m := by
  cases l with
  | nil =>
    refine ⟨.refl _,?_⟩
    intro m hm
    rw [hm.eq_nil,order,variation]
    norm_num
  | cons x l =>
    let n := (univ : Finset (X × X)).sup fun p => G.dist p.1 p.2
    have hd : ∀ y z, G.dist y z ≤ n := fun y z =>
      le_sup (f := fun p : X × X => G.dist p.1 p.2) (mem_univ (y,z))
    let S := (x::l).toFinset
    obtain ⟨hp,hq⟩ := run_spec hc hd l.length [x] l (by simp) le_rfl hl (V := S) rfl
    refine ⟨hp,fun m hm => ?_⟩
    have he := path_charge G S hd m (fun u hu => List.mem_toFinset.mpr (hm.mem_iff.mp hu))
    rw [List.toFinset_eq_of_perm _ _ hm] at he
    have hv : potential G S S n ≤ n + variation G m := he
    simp only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,potential_one,variation] at hq
    rw [order]
    linarith

#print axioms order_spec
end KiwiLean.R412.Routing.Greedy
