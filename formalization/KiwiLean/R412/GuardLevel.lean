import KiwiLean.R412.GuardLayer

/-!
# R412: the clock retry bound holds on arbitrary rational input

Test all the layer tables before drawing, and the newly formed
joint pseudometric before using it. When a table is invalid this
step ends the candidate, independently of any later bits. The
retry bound is uniform even over malformed adaptive paths.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact.Kit
open Shifts.Exact PrivateGrid

variable {X I : Type*} [Fintype X] [DecidableEq X] {k M N m T : ℕ}

def checked (Q : Kit X I M N m) (x : X) (hm : 0 < M) (w : Script X M N T) :=
  Guarded.fold (Q.guarded hm) (Stage.start x hm) (N+1) w

theorem Models.checked_eq {Q : Kit X I M N m} {C : Clock X I M N m}
    (H : Q.Models C) (hi : C.Input) (x : X) (hm : 0 < M) (w : Script X M N T) :
    Q.checked x hm w = (Q.full x hm w).map some :=
  Guarded.agrees (R := fun s n => Stage.Good s C n) (N := N+1) (Stage.start_good C x hm)
    (fun _ _ hj hr _ _ hu => H.step_spec hr (Nat.le_of_lt_succ hj) hu)
    (fun _ _ hj hr u => H.guarded_step hm hi hr (Nat.le_of_lt_succ hj) u) le_rfl w

variable (Q : Kit X I (4096*k) N m) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (hm : 0 < 4096*k) (S : Stage X (4096*k)) (j T : ℕ)

include hk hn

theorem conclude_bound (hv : ∀ x, x ∈ Q.vertices) (hu : 0 < Q.u j)
    (c : Colors X (Cell X (4096*k)) (4096*k)) :
    prob (fun w : Tape X (4096*k) T => Q.conclude hm S j c w = none) ≤ (1/2:ℝ)^T := by
  by_cases h : metricOK (Q.table S j c) = true
  · obtain ⟨_,hd⟩ := (metricOK_iff _).mp h
    simp only [conclude,ite_eq_left h,finish,Option.map_eq_none_iff]
    exact tape_failure hd hv hu hk hn hm T
  simp [conclude,h,prob,mass]

theorem guarded_bound :
    prob (fun w : Deal X (4096*k) T => Q.guarded hm S j w = none) ≤
      slots X (4096*k)*(1/2:ℝ)^T := by
  by_cases h : Q.allow S j = true
  · have hh := h
    rw [allow,decide_eq_true_iff] at hh
    obtain ⟨hv,hs,hu,hl⟩ := hh
    obtain ⟨_,hd⟩ := (Layer.validQ_iff _).mp hl
    have hc := hd.color_failure hv hs (show 0 < α (4096*k) by unfold α; positivity)
      hk hn hm T
    let P := fun u : Layer.Coins X (Cell X (4096*k)) (4096*k) T => Q.colors hm S j u = none
    let F := fun w : Deal X (4096*k) T => Q.guarded hm S j w = none
    have hb (u) (hu' : ¬P u) : prob (fun w => F (u,w)) ≤ (1/2:ℝ)^T := by
      obtain ⟨c,hc'⟩ := Option.ne_none_iff_exists'.mp hu'
      simp only [F,guarded,ite_eq_left h,hc']
      exact Q.conclude_bound hk hn hm S j T hv hu c
    refine (prob_bind P F (by positivity) hb).trans ((add_le_add_left hc _).trans_eq ?_)
    rw [slots,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  simp [guarded,h,prob,mass]

theorem checked_bound (x : X) :
    prob (fun w : Script X (4096*k) N T => Q.checked x hm w = none) ≤
      ((N+1)*slots X (4096*k):ℕ)*(1/2:ℝ)^T := by
  rw [Nat.cast_mul,mul_assoc]
  exact Guarded.failure (by positivity) (fun s i _ => Q.guarded_bound hk hn hm s i T)

#print axioms Models.checked_eq
#print axioms checked_bound
end KiwiLean.R412.Bump.Exact.Kit
