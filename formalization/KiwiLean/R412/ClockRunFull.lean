import KiwiLean.R412.ClockPayload
import KiwiLean.R412.TrialPayload
import KiwiLean.R412.ClockKernelProbability

/-!
# R412: the adaptive solver returns a rational terminal table

Both solvers inspect exactly the same rows and use the same tape.
Keeping the last table adds no new random variables or oracle call.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact.RandomClock
open Adaptive Adaptive.ExactLP Clock.ExactClock PrivateGrid

variable {X I Y ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {m M N T b : ℕ}

def fullKernel (P : System ι m) (o : List ι) (b : ℕ) (d : Coordinates X m) (v : List X)
    (Q : Point m → Kit X I M N m) (x : X) (hm : 0 < M) (T : ℕ) :=
  (kernel P o b d v Q x hm T).carrying Stage.tower (fun y u => (Q y).full x hm u)

def solveFull (P : System ι m) (o : List ι) (b : ℕ) (d : Coordinates X m) (v : List X)
    (Q : Point m → Kit X I M N m) (x : X) (hm : 0 < M) (T : ℕ)
    (w : Tape X M N m T) :=
  let check := countedDecision P o b
  if check.1 then
    ((fullKernel P o b d v Q x hm T).run w).map
      (fun s => {s with charge := check.2+s.charge})
  else none

variable {P : System ι m} {o : List ι} {d : Coordinates X m} {v : List X}
    {Q : Point m → Kit X I M N m} {R : Point m → Clock X I M N m → Prop}
    {x : X} {hm : 0 < M}

theorem project_solveFull (u : Tape X M N m T) :
    (solveFull P o b d v Q x hm T u).map (Progress.project Stage.tower) =
      solve P o b d v Q x hm T u := by
  have he : ((fullKernel P o b d v Q x hm T).run u).map (Progress.project Stage.tower) =
      (kernel P o b d v Q x hm T).run u :=
    (kernel P o b d v Q x hm T).project_run Stage.tower
      (fun y w => (Q y).full x hm w) (fun _ _ => rfl) u
  simp only [solveFull,solve,← he]
  split
  · rw [Option.map_map,Option.map_map]
    rfl
  rfl

theorem solveFull_none (u : Tape X M N m T) :
    solveFull P o b d v Q x hm T u = none ↔ solve P o b d v Q x hm T u = none := by
  rw [← project_solveFull, Option.map_eq_none_iff]

variable [PseudoMetricSpace Y] {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}

theorem Supplies.full_sound (H : Supplies P.feasible d v Q R)
    (ho : ∀ i, i ∈ o) (hbox : P.box) (hbits : P.bits b)
    (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i) (hw : d.Witness w scales f N)
    (hd : 0 < m) (x : X) (hm : 0 < M) (T : ℕ) :
    let A := cutBound N (Fintype.card X)
    ∃ z, (fullKernel P o b d v Q x hm T).Sound P.feasible (oracle P o b) z (PassedFull Q R)
      (Fintype.card ι) b (work m (Fintype.card ι) o.length b A) := by
  obtain ⟨z,hk⟩ := H.kernel_sound ho hbox hbits hbase hw hd x hm T
  exact ⟨z,hk.log,hk.witness,fun _ hy _ _ ht hi => H.passed_full hy ht hi,
    fun _ hy t _ hi => hk.cut _ hy t.tower _ hi⟩

theorem Supplies.solved_full (H : Supplies P.feasible d v Q R)
    (ho : ∀ i, i ∈ o) (hbox : P.box) (hbits : P.bits b)
    (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i) (hw : d.Witness w scales f N)
    (hd : 0 < m) {u : Tape X M N m T} {s : Progress (Stage X M) m}
    (hs : solveFull P o b d v Q x hm T u = some s) :
    let A := cutBound N (Fintype.card X)
    P.feasible s.x ∧ Precision s.x (solutionBits m (Fintype.card ι) b A) ∧
    s.charge ≤ lpInspections m (Fintype.card ι) o.length b A ∧
    ∃ S, s.found = some S ∧ PassedFull Q R s.x S := by
  obtain ⟨z,hk⟩ := H.full_sound ho hbox hbits hbase hw hd x hm T
  simp only [solveFull] at hs
  split at hs
  · obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨hf,hp,hc,he⟩ := hk.run_spec hr
    exact ⟨hf,hp,Nat.add_le_add (countedDecision_spec ho P b).2 hc,he⟩
  contradiction

#print axioms project_solveFull
#print axioms Supplies.solved_full
end KiwiLean.R412.Bump.Exact.RandomClock
