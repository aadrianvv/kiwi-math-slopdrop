import KiwiLean.R412.RestartAccounting
import KiwiLean.R412.ClockKernelCost

/-!
# R412: the guarded LP kernel has bounded cost on all guesses

A positive Boolean guard gives the base feasibility needed to control
costs. There is no assumption of a correct geometric guess or of a true
embedding. Even the row tests incurred by a final, unsuccessful restart
of the solver fit the bound. A negative guard only charges the initial
decision, as below.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact.RandomClock
open Adaptive Adaptive.ExactLP Clock.ExactClock PrivateGrid

variable {X I ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {m M N T b j : ℕ} {P : System ι m} {o : List ι} {d : Coordinates X m} {v : List X}
    {Q : Point m → Kit X I M N m} {x : X} {hm : 0 < M}
    {s : Progress (Tower X M) m} {w : Fin j → Kit.Script X M N T}

theorem limited (hv : ∀ i, i ∈ v) : (kernel P o b d v Q x hm T).Limited := by
  intro y t a h
  obtain ⟨⟨c,u⟩,hc,he⟩ := Option.map_eq_some_iff.mp h
  rw [← he]
  exact scan_short d hv hc

theorem guard_cost (ho : ∀ i, i ∈ o) (N r : ℕ) :
    (countedDecision P o b).2 ≤ lpInspections m (Fintype.card ι) o.length b (cutBound N r) :=
  (countedDecision_spec ho P b).2.trans (Nat.le_add_right ..)

theorem prefix_budget (ho : ∀ i, i ∈ o) (hbox : P.box) (hbits : P.bits b)
    (hd : 0 < m) (hv : ∀ i, i ∈ v) (hg : (countedDecision P o b).1 = true)
    (hj : j ≤ outer m (cutBound N (Fintype.card X)))
    (hs : let K := kernel P o b d v Q x hm T; evolve K.step K.start j w = some s) :
    let A := cutBound N (Fintype.card X)
    let L := lpInspections m (Fintype.card ι) o.length b A
    P.feasible s.x ∧ (∀ i, Short (solutionBits m (Fintype.card ι) b A+1) (s.x i)) ∧
    (countedDecision P o b).2 + s.charge ≤ L ∧
    (j < outer m A → ∀ u, (countedDecision P o b).2 +
      (s.charge + (kernel P o b d v Q x hm T).inspected s u) ≤ L) := by
  intro A L
  let K := kernel P o b d v Q x hm T
  have he := countedDecision_spec ho P b
  obtain ⟨z,hz⟩ := (decision_spec ho hbox hbits).mp (he.1.symm.trans hg)
  obtain ⟨hl,_,hen⟩ := oracle_spec ho hbox hbits hz
  let C := work m (Fintype.card ι) o.length b A
  have H : Ledger P.feasible (oracle P o b) K.meter (Fintype.card ι) b K.A C :=
    ⟨hd,by change 0 < cutBound N (Fintype.card X); unfold cutBound; omega,
      hl,hen,fun _ => countedOracle_spec ho P b⟩
  have hK : K.Limited := limited hv
  have hp := TrialKernel.prefix_safe H hK hj hs
  have hq : j*inner m K.A ≤ total m K.A := Nat.mul_le_mul_right _ hj
  refine ⟨hp.pos.feasible,hp.pos.bits H hq, Nat.add_le_add he.2
    (hp.bill.trans (Nat.mul_le_mul_right C (Nat.add_le_add_right hq 1))),?_⟩
  intro hj' u
  have hr : (j+1)*inner m K.A ≤ total m K.A := Nat.mul_le_mul_right _ hj'
  exact Nat.add_le_add he.2 ((TrialKernel.step_safe H hK hp hj' u).1.trans
    (Nat.mul_le_mul_right C (Nat.add_le_add_right hr 1)))

#print axioms guard_cost
#print axioms prefix_budget
end KiwiLean.R412.Bump.Exact.RandomClock
