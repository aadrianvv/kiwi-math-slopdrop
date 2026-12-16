import KiwiLean.R412.ClockKernel
import KiwiLean.R412.RandomRestartBound

/-!
# R412: the adaptive solver takes actual generated clock data

The execution takes the rational LP, a rational kit constructor and
a tape. The witness used here never appears in the program, and the
optimizer is the exact measured implementation rather than an oracle.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact.RandomClock
open Adaptive Adaptive.ExactLP Clock.ExactClock

variable {X I Y ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  {m M N T b : ℕ}

def kernel (P : System ι m) (o : List ι) (b : ℕ) (d : Coordinates X m) (v : List X)
    (Q : Point m → Kit X I M N m) (x : X) (hm : 0 < M) (T : ℕ) :
    TrialKernel (Kit.Script X M N T) (Tower X M) m where
  A := cutBound N (Fintype.card X)
  meter := countedOracle P o b
  draw y u := (Q y).build x hm u
  inspect := inspect d v N

def work (m n ℓ b A : ℕ) := rowTests m n ℓ b (width m n b A)

variable {P : System ι m} {o : List ι} {d : Coordinates X m} {v : List X}
    {Q : Point m → Kit X I M N m} {R : Point m → Clock X I M N m → Prop}
    [PseudoMetricSpace Y] {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}

theorem Supplies.kernel_sound (H : Supplies P.feasible d v Q R)
    (ho : ∀ i, i ∈ o) (hbox : P.box) (hbits : P.bits b)
    (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i) (hw : d.Witness w scales f N)
    (hd : 0 < m) (x : X) (hm : 0 < M) (T : ℕ) :
    let A := cutBound N (Fintype.card X)
    ∃ z, (kernel P o b d v Q x hm T).Sound P.feasible (oracle P o b) z (Passed Q R)
      (Fintype.card ι) b (work m (Fintype.card ι) o.length b A) := by
  intro A
  obtain ⟨z,hz,hp⟩ := rational_paths P.row P.rhs w hbase ((N+1)*Fintype.card X)
  obtain ⟨hl,_,he⟩ := oracle_spec ho hbox hbits (P := P) (x := z) hz
  obtain ⟨C,_,_,_,hv,_,_⟩ := H z hz
  have hcov : ∀ y, y ∈ v := hv ▸ C.data.complete
  refine ⟨z,⟨hd,?_,hl,he,fun _ => countedOracle_spec ho P b⟩,hz,?_,?_⟩
  · change 0 < cutBound N (Fintype.card X)
    unfold cutBound
    omega
  · intro y hy u t ht ht'
    exact H.passed hy (s := u) (x := x) (hm := hm) ht ht'
  intro y hy t a hh
  exact H.cut hcov hw hp hy (A := t) hh

/-- This includes the explicit guard and measures all LP row tests
of the successfully terminated execution. -/
def solve (P : System ι m) (o : List ι) (b : ℕ) (d : Coordinates X m) (v : List X)
    (Q : Point m → Kit X I M N m) (x : X) (hm : 0 < M) (T : ℕ)
    (w : Fin (outer m (cutBound N (Fintype.card X))) → Kit.Script X M N T) :=
  let check := countedDecision P o b
  if check.1 then
    ((kernel P o b d v Q x hm T).run w).map
      (fun s => {s with charge := check.2+s.charge})
  else none

theorem solve_eq {x : X} {hm : 0 < M} (ho : ∀ i, i ∈ o) (hbox : P.box)
    (hbits : P.bits b) (h : ∃ z, P.feasible z) :
    solve P o b d v Q x hm T = fun u =>
      ((kernel P o b d v Q x hm T).run u).map
        (fun s => {s with charge := (countedDecision P o b).2+s.charge}) := by
  have he := (countedDecision_spec ho P b).1.trans ((decision_spec ho hbox hbits).mpr h)
  funext u
  simp only [solve,he,ite_true]

#print axioms Supplies.kernel_sound
end KiwiLean.R412.Bump.Exact.RandomClock
