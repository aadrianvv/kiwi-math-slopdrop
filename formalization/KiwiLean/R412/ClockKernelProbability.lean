import KiwiLean.R412.ClockKernelCost

/-!
# R412: the adaptive clock succeeds in at most two expected full tapes

Every attempted clock is produced from its own fresh block of the
finite tape. The threshold absorbs the polynomial number of adaptive
restarts. The search is guarded, so this is not a promise of success
on an infeasible geometric guess.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact.RandomClock
open Adaptive Adaptive.ExactLP Clock.ExactClock PrivateGrid

variable {X I Y ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {m k N T b : ℕ} {P : System ι m} {o : List ι} {d : Coordinates X m} {v : List X}
    {Q : Point m → Kit X I (4096*k) N m} {R : Point m → Clock X I (4096*k) N m → Prop}
    [PseudoMetricSpace Y] {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}

theorem Supplies.half (H : Supplies P.feasible d v Q R)
    (ho : ∀ i, i ∈ o) (hbox : P.box) (hbits : P.bits b)
    (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i) (hw : d.Witness w scales f N)
    (hd : 0 < m) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (x : X) (hm : 0 < 4096*k) (ht : attempts (Fintype.card X) (4096*k) N m ≤ T) :
    2 * mass (fun u => solve P o b d v Q x hm T u = none) ≤
      Fintype.card (Tape X (4096*k) N m T) := by
  let K := kernel P o b d v Q x hm T
  let B := (N+1)*Kit.slots X (4096*k)
  obtain ⟨z,hk'⟩ := H.kernel_sound ho hbox hbits hbase hw hd x hm T
  have hd' (y) (hy : P.feasible y) :
      prob (fun u => K.draw y u = none) ≤ B*(1/2:ℝ)^T := by
    obtain ⟨C,hQ,hC,_⟩ := H y hy
    exact hQ.build_failure hC hk hn x hm T
  have hprob : prob (fun u => solve P o b d v Q x hm T u = none) ≤ 1/2 := by
    rw [solve_eq ho hbox hbits ⟨z,hk'.witness⟩]
    simp only [Option.map_eq_none_iff]
    refine (hk'.run_failure (p := B*(1/2:ℝ)^T) (by positivity) hd').trans ?_
    rw [← mul_assoc,← Nat.cast_mul]
    exact finite_budget T (by unfold B; rw [Kit.slots_eq]; exact ht)
  have hp : (0:ℝ) < Fintype.card (Tape X (4096*k) N m T) := by
    exact_mod_cast Fintype.card_pos
  rw [prob,div_le_iff₀ hp] at hprob
  linarith

theorem Supplies.expected (H : Supplies P.feasible d v Q R)
    (ho : ∀ i, i ∈ o) (hbox : P.box) (hbits : P.bits b)
    (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i) (hw : d.Witness w scales f N)
    (hd : 0 < m) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (x : X) (hm : 0 < 4096*k) (ht : attempts (Fintype.card X) (4096*k) N m ≤ T) :
    ∃ E : ℝ, HasSum (rejectPrefix (fun u => solve P o b d v Q x hm T u = none)) E ∧ E ≤ 2 :=
  expected_draws _ (H.half ho hbox hbits hbase hw hd hk hn x hm ht)

#print axioms Supplies.half
#print axioms Supplies.expected
end KiwiLean.R412.Bump.Exact.RandomClock
