import KiwiLean.R412.ClockStepBudget
import KiwiLean.R412.AdaptiveTape

/-!
# R412: the complete random tape for clock histories

For every modeled input the program below either reports failure
or produces a self-labelled tower and an exact complete history.
One finite tape has success probability at least one half. This is
a bound for a full history, not just for one randomly chosen cell.
Each accepted level uses the metric of the actual previous prefix.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact.Kit
open Shifts Shifts.Exact PrivateGrid

variable {X I : Type*} [Fintype X] [DecidableEq X] {M N m T k : ℕ}

abbrev Script (X : Type*) (M N T : ℕ) := Fin (N+1) → Deal X M T

def build (Q : Kit X I M N m) (x : X) (hm : 0 < M) (w : Script X M N T) :=
  (evolve (Q.step hm) (Stage.start x hm) (N+1) w).map Stage.tower

def trials (n M N : ℕ) := 2*((N+1)*(M*n+2))

def bits (n M N T : ℕ) := ((M+5)*n*M*T*(M*n+2))*(N+1)

theorem card_script (X : Type*) [Fintype X] [DecidableEq X] (M N T : ℕ) :
    Fintype.card (Script X M N T) = 2^bits (Fintype.card X) M N T := by
  simp only [Script,Deal,Layer.Coins,Tape,Batch,Trial,Word,Cell,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_prod,Fintype.card_option,← pow_mul,← pow_add]
  rw [bits]
  congr 1

theorem Models.build_spec {Q : Kit X I M N m} {C : Clock X I M N m} (H : Q.Models C)
    {x : X} {hm : 0 < M} {w : Script X M N T} {A : Tower X M} (h : Q.build x hm w = some A) :
    ∃ W, C.Complete W ∧ W.previous 0 = Clock.initial X ∧ W.tower = A ∧ A.SelfNamed := by
  obtain ⟨S,hs,rfl⟩ := Option.map_eq_some_iff.mp h
  have he : S.Good C (N+1) := evolve_spec (R := fun s n => Stage.Good s C n)
    (N := N+1) (Stage.start_good C x hm)
    (fun _ _ hj hr _ _ hu => H.step_spec hr (Nat.le_of_lt_succ hj) hu) le_rfl hs
  exact Stage.completes he

variable {Q : Kit X I (4096*k) N m} {C : Clock X I (4096*k) N m}

theorem Models.build_failure (H : Q.Models C) (hi : C.Input)
    (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (x : X) (hm : 0 < 4096*k) (T : ℕ) :
    prob (fun w : Script X (4096*k) N T => Q.build x hm w = none) ≤
      ((N+1)*slots X (4096*k):ℕ)*(1/2:ℝ)^T := by
  have he := evolve_failure (f := fun s j (u : Deal X (4096*k) T) => Q.step hm s j u)
    (R := fun s n => Stage.Good s C n) (N := N+1) (Stage.start_good C x hm)
    (fun _ _ hj hr _ _ hu => H.step_spec hr (Nat.le_of_lt_succ hj) hu)
    (p := (slots X (4096*k):ℝ)*(1/2)^T) (by positivity)
    (fun _ _ hj hr => H.step_failure hi hr (Nat.le_of_lt_succ hj) hk hn hm T) le_rfl
  simpa only [build,Option.map_eq_none_iff,Nat.cast_mul,mul_assoc] using he

theorem Models.build_half (H : Q.Models C) (hi : C.Input)
    (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) (x : X) (hm : 0 < 4096*k)
    (ht : trials (Fintype.card X) (4096*k) N ≤ T) :
    2 * mass (fun w : Script X (4096*k) N T => Q.build x hm w = none) ≤
      Fintype.card (Script X (4096*k) N T) := by
  have hh := (H.build_failure hi hk hn x hm T).trans
    (finite_budget T (by rwa [slots_eq]))
  have hp : (0:ℝ) < Fintype.card (Script X (4096*k) N T) := by
    exact_mod_cast Fintype.card_pos
  rw [prob,div_le_iff₀ hp] at hh
  linarith

theorem Models.build_expected (H : Q.Models C) (hi : C.Input)
    (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) (x : X) (hm : 0 < 4096*k)
    (ht : trials (Fintype.card X) (4096*k) N ≤ T) :
    ∃ E : ℝ, HasSum (rejectPrefix (fun w : Script X (4096*k) N T =>
      Q.build x hm w = none)) E ∧ E ≤ 2 :=
  expected_draws _ (H.build_half hi hk hn x hm ht)

#print axioms card_script
#print axioms Models.build_spec
#print axioms Models.build_expected
end KiwiLean.R412.Bump.Exact.Kit
