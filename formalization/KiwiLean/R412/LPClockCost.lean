import KiwiLean.R412.LPAdaptiveRun
import KiwiLean.R412.LPCountedOracle
import KiwiLean.R412.ExecutableClock

/-!
# R412: the LP row inspections of the full adaptive clock kernel

This bound is independent of the test stream and holds regardless of
whether the geometric guess succeeds. The executable guarded version
rejects infeasible polytopes after one decision. On each feasible base
it performs precisely the same updates as ExactClock.run. Constructing
the probe stream, evaluating the paths and sampling the grids are
separate costs, not charged to this counter.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Clock.ExactClock
open Adaptive
open KiwiLean.R412.Adaptive.ExactLP

variable {ι X S : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {m N b : ℕ}

def counted (P : System ι m) (order : List ι) (b N : ℕ) (d : Coordinates X m)
    (vertices : List X) (lists : S → Point m → List (Probe X N))
    (next : S → Point m → Probe X N → S) (s : S) : Option (S × Point m) × ℕ :=
  let check := countedDecision P order b
  if check.1 then
    let stage := measured (countedOracle P order b) (d.scan vertices lists next)
      (cutBound N (Fintype.card X)) s
    (stage.1,check.2+stage.2)
  else (none,check.2)

def lpInspections (m n ℓ b A : ℕ) :=
  testCount m n ℓ b + (total m A+1) * rowTests m n ℓ b (width m n b A)

variable {P : System ι m} {order : List ι} {vertices : List X}

theorem counted_spec (ho : ∀ i, i ∈ order) (hb : P.box) (hs : P.bits b)
    (hm : 0 < m) (hv : ∀ x, x ∈ vertices) (d : Coordinates X m)
    (lists : S → Point m → List (Probe X N))
    (next : S → Point m → Probe X N → S) (s : S) :
    let z := counted P order b N d vertices lists next s
    let A := cutBound N (Fintype.card X)
    ((∃ x, P.feasible x) → z.1 = run P order b N d vertices lists next s) ∧
    ((¬∃ x, P.feasible x) → z.1 = none) ∧
    z.2 ≤ lpInspections m (Fintype.card ι) order.length b A := by
  intro z A
  obtain ⟨he,hc⟩ := countedDecision_spec ho P b
  by_cases h : ∃ x, P.feasible x
  · have hh := he.trans ((decision_spec ho hb hs).mpr h)
    obtain ⟨x,hx⟩ := h
    obtain ⟨hl,_,hen⟩ := oracle_spec ho hb hs hx
    have H : Ledger P.feasible (oracle P order b) (countedOracle P order b)
        (Fintype.card ι) b A (rowTests m (Fintype.card ι) order.length b
          (width m (Fintype.card ι) b A)) :=
      ⟨hm,by unfold A cutBound; omega,hl,hen,fun _ => countedOracle_spec ho P b⟩
    have ht : BoundedCuts (d.scan vertices lists next) A :=
      fun _ _ _ _ h => scan_short d hv h
    obtain ⟨hq,hk⟩ := measured_spec H ht s
    simp only [z,counted,hh,ite_true]
    exact ⟨fun _ => hq,fun h => (h ⟨x,hx⟩).elim,Nat.add_le_add hc hk⟩
  have hh : (countedDecision P order b).1 ≠ true :=
    fun ht => h ((decision_spec ho hb hs).mp (he.symm.trans ht))
  simp only [z,counted,ite_eq_right hh]
  exact ⟨fun ht => (h ht).elim,fun _ => trivial,hc.trans (Nat.le_add_right ..)⟩

#print axioms counted_spec
end KiwiLean.R412.Bump.Clock.ExactClock
