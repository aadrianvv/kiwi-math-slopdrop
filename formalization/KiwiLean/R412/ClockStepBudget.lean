import KiwiLean.R412.ClockStep
import KiwiLean.R412.AdaptiveCoins

/-!
# R412: the conditional failure bound for one forward transition

The metric seen by the carrier sampler depends on every preceding
coloring, including those just drawn. The product estimate therefore
conditions on the entire collection of color tapes.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Exact.Kit
open Shifts.Exact PrivateGrid

variable {X I : Type*} [Fintype X] [DecidableEq X] {k N m h : ℕ}

def slots (X : Type*) [Fintype X] (M : ℕ) := Fintype.card (Option (Cell X M)) + 1

omit [DecidableEq X] in
lemma slots_eq (M : ℕ) :
    slots X M = M * Fintype.card X + 2 := by simp [slots,Cell,add_assoc]

variable {Q : Kit X I (4096*k) N m} {C : Clock X I (4096*k) N m}
  {S : Stage X (4096*k)} {W : History X (4096*k)}

theorem Models.finish_failure (H : Q.Models C) (hi : C.Input)
    (ht : S.Tracks W h) (hh : h ≤ N) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (hm : 0 < 4096*k) (c : Colors X (Cell X (4096*k)) (4096*k)) (T : ℕ) :
    prob (fun w : Tape X (4096*k) T => Q.finish hm S h c w = none) ≤ (1/2:ℝ)^T := by
  have hu : 0 < Q.u h := by
    have hh' := (hi.scales hh).small_pos
    rw [← H.u_eq hh] at hh'
    exact_mod_cast hh'
  simp only [finish,Option.map_eq_none_iff]
  exact tape_failure (H.table_eq ht hh c) H.cover hu hk hn hm T

theorem Models.step_failure (H : Q.Models C) (hi : C.Input)
    (hs : S.Good C h) (hh : h ≤ N) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (hm : 0 < 4096*k) (T : ℕ) :
    prob (fun w : Deal X (4096*k) T => Q.step hm S h w = none) ≤
      slots X (4096*k)*(1/2:ℝ)^T := by
  obtain ⟨W,_,_,ht⟩ := hs
  have hv : 0 < Q.v h := by
    have hh' := (hi.scales hh).width_pos
    rw [← H.v_eq hh] at hh'
    exact_mod_cast hh'
  have ha : 0 < α (4096*k) := by unfold α; positivity
  let P := fun u : Layer.Coins X (Cell X (4096*k)) (4096*k) T => Q.colors hm S h u = none
  let F := fun w : Deal X (4096*k) T => Q.step hm S h w = none
  have hc := (H.atLevel_eq ht hh).color_failure H.cover hv ha hk hn hm T
  have hb (u) (hu : ¬P u) : prob (fun w => F (u,w)) ≤ (1/2:ℝ)^T := by
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hu
    simp only [F,step,hc]
    exact H.finish_failure hi ht hh hk hn hm c T
  refine (prob_bind P F (by positivity) hb).trans ((add_le_add_left hc _).trans_eq ?_)
  rw [slots,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

#print axioms Models.step_failure
end KiwiLean.R412.Bump.Exact.Kit
