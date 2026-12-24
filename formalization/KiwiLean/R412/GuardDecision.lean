import KiwiLean.R412.GuardLevel
import KiwiLean.R412.GuardKernel

/-!
# R412: the LP/search guard for every attempted guess

An infeasible matrix or exhausted correction does not request
fresh random bits. The half bound is unconditional apart from the
public tape dimensions. On a correct input the guarded run agrees
pointwise with the full solver. In particular every draw that did
not produce the witness still gets repeated, never discarded.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Bump.Exact.RandomClock
open Adaptive Adaptive.ExactLP Clock.ExactClock PrivateGrid

variable {X I Y ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {m M N T b k : ℕ}

def guarded (P : System ι m) (o : List ι) (b : ℕ) (d : Coordinates X m) (v : List X)
    (Q : Point m → Kit X I M N m) (x : X) (hm : 0 < M) (T : ℕ)
    (w : Tape X M N m T) : Guarded (Progress (Stage X M) m) :=
  let check := countedDecision P o b
  if check.1 then
    ((fullKernel P o b d v Q x hm T).attempt (fun y u => (Q y).checked x hm u) w).map
      (fun r => r.map (fun s => {s with charge := check.2+s.charge}))
  else some none

theorem guarded_failure (P : System ι m) (o : List ι) (b : ℕ) (d : Coordinates X m)
    (v : List X) (Q : Point m → Kit X I (4096*k) N m) (x : X) (hm : 0 < 4096*k)
    (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (ht : attempts (Fintype.card X) (4096*k) N m ≤ T) :
    prob (fun u => guarded P o b d v Q x hm T u = none) ≤ 1/2 := by
  by_cases h : (countedDecision P o b).1 = true
  · simp only [guarded,ite_eq_left h,Option.map_eq_none_iff]
    let B := (N+1)*Kit.slots X (4096*k)
    let K := fullKernel P o b d v Q x hm T
    refine le_trans (K.attempt_retry (test := fun y w => (Q y).checked x hm w)
      (p := B*(1/2:ℝ)^T) (by positivity) (fun y => (Q y).checked_bound hk hn hm T x)) ?_
    rw [← mul_assoc,← Nat.cast_mul]
    exact finite_budget T (by unfold B; rw [Kit.slots_eq]; exact ht)
  simp [guarded,h,prob,PrivateGrid.mass]

variable [PseudoMetricSpace Y] {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}
    {P : System ι m} {o : List ι} {d : Coordinates X m} {v : List X}
    {Q : Point m → Kit X I M N m} {R : Point m → Clock X I M N m → Prop}

theorem Supplies.guarded_eq (H : Supplies P.feasible d v Q R)
    (ho : ∀ i, i ∈ o) (hbox : P.box) (hbits : P.bits b)
    (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i) (hw : d.Witness w scales f N)
    (hd : 0 < m) (x : X) (hm : 0 < M) (u : Tape X M N m T) :
    guarded P o b d v Q x hm T u = (solveFull P o b d v Q x hm T u).map some := by
  obtain ⟨z,hz⟩ := H.full_sound ho hbox hbits hbase hw hd x hm T
  have he := (countedDecision_spec ho P b).1.trans
    ((decision_spec ho hbox hbits).mpr ⟨z,hz.witness⟩)
  have hh := hz.attempt_eq (test := fun y r => (Q y).checked x hm r) (by
    intro y hy r
    obtain ⟨C,hQ,hC,_⟩ := H y hy
    exact hQ.checked_eq hC x hm r) u
  simp only [guarded,solveFull,he,ite_true,hh,Option.map_map]
  rfl

#print axioms guarded_failure
#print axioms Supplies.guarded_eq
end KiwiLean.R412.Bump.Exact.RandomClock
