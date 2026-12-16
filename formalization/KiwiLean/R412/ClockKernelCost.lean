import KiwiLean.R412.ClockKernelLedger

/-!
# R412: the exact output and finite tape size of the adaptive kernel

No list of realized probes, carrier maps, successful history or LP
oracle is supplied. Every solved result includes the terminal tower
as actual output. The certificate identifies it with a complete
history and carries any extra geometric relation supplied by the
rational kit constructor.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact.RandomClock
open Adaptive Adaptive.ExactLP Clock.ExactClock

abbrev Tape (X : Type*) [Fintype X] (M N m T : ℕ) :=
  Fin (outer m (cutBound N (Fintype.card X))) → Kit.Script X M N T

def tapeBits (n M N m T : ℕ) :=
  Kit.bits n M N T * outer m (cutBound N n)

def attempts (n M N m : ℕ) :=
  2 * (outer m (cutBound N n) * ((N+1)*(M*n+2)))

theorem card_tape (X : Type*) [Fintype X] [DecidableEq X] (M N m T : ℕ) :
    Fintype.card (Tape X M N m T) = 2^tapeBits (Fintype.card X) M N m T := by
  unfold Tape
  rw [Fintype.card_fun,Kit.card_script,Fintype.card_fin,← pow_mul,tapeBits]

variable {X I Y ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {m M N T b : ℕ} {P : System ι m} {o : List ι} {d : Coordinates X m} {v : List X}
    {Q : Point m → Kit X I M N m} {R : Point m → Clock X I M N m → Prop}
    [PseudoMetricSpace Y] {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}

theorem Supplies.solved (H : Supplies P.feasible d v Q R)
    (ho : ∀ i, i ∈ o) (hbox : P.box) (hbits : P.bits b)
    (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i) (hw : d.Witness w scales f N)
    (hd : 0 < m) {x : X} {hm : 0 < M} {u : Tape X M N m T} {s : Progress (Tower X M) m}
    (hs : solve P o b d v Q x hm T u = some s) :
    let A := cutBound N (Fintype.card X)
    P.feasible s.x ∧ Precision s.x (solutionBits m (Fintype.card ι) b A) ∧
    s.charge ≤ lpInspections m (Fintype.card ι) o.length b A ∧
    ∃ B, s.found = some B ∧ Passed Q R s.x B := by
  obtain ⟨z,hk⟩ := H.kernel_sound ho hbox hbits hbase hw hd x hm T
  rw [solve_eq ho hbox hbits ⟨z,hk.witness⟩] at hs
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hf,hp,hc,he⟩ := hk.run_spec hr
  exact ⟨hf,hp,Nat.add_le_add (countedDecision_spec ho P b).2 hc,he⟩

theorem solve_reject (ho : ∀ i, i ∈ o) (hbox : P.box) (hbits : P.bits b)
    (h : ¬∃ z, P.feasible z) (x : X) (hm : 0 < M) (u : Tape X M N m T) :
    solve P o b d v Q x hm T u = none := by
  have he : ¬(countedDecision P o b).1 = true :=
    fun ht => h ((decision_spec ho hbox hbits).mp ((countedDecision_spec ho P b).1.symm.trans ht))
  simp only [solve,ite_eq_right he]

#print axioms card_tape
#print axioms Supplies.solved
#print axioms solve_reject
end KiwiLean.R412.Bump.Exact.RandomClock
