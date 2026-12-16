import KiwiLean.R412.ShortTables
import KiwiLean.R412.ClockScoreBits
import KiwiLean.R412.ClockAccounting

/-!
# R412: the precision bound on actual calls to the static evaluator

The random clock receives one static table. Its profiles, masks,
padding tests, tower and LP point are recomputed by the program.
Only the raw input has a size hypothesis. Bit bounds apply to every
executed prefix, including prefixes preceding a failed draw. The
charged quantity is LP row inspections, not total machine steps.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Bump.Exact.Tables
open Adaptive Adaptive.ExactLP Clock.ExactClock RandomClock PrivateGrid Shifts Shifts.Exact

variable {X I L E ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {m M N T b j a r k : ℕ} {n : E → ℕ} {P : System ι m} {o : List ι}
    {D : Tables X I L E N m n} {x : X} {hm : 0 < M}
    {s : Progress (Tower X M) m} {w : Fin j → Kit.Script X M N T}

def tableQueryBits (v M N m l a r k rows b : ℕ) :=
  kitBits M a (solutionBits m rows b (cutBound N v)+1) l r k

theorem StaticBits.call (H : D.StaticBits a r k) (ho : ∀ i, i ∈ o) (hb : P.box)
    (hs : P.bits b) (hd : 0 < m) (hg : (countedDecision P o b).1 = true)
    (hj : j < outer m (cutBound N (Fintype.card X)))
    (hw : let K := kernel P o b D.coor D.vertices (D.kit M) x hm T
          evolve K.step K.start j w = some s) :
    let V := Fintype.card X
    let B := tableQueryBits V M N m D.labels.labels.card a r k (Fintype.card ι) b
    let K := kernel P o b D.coor D.vertices (D.kit M) x hm T
    P.feasible s.x ∧ (D.kit M s.x).InputBits B ∧
    ∀ u, (countedDecision P o b).2 + (s.charge + K.inspected s u) ≤
      lpInspections m (Fintype.card ι) o.length b (cutBound N V) := by
  obtain ⟨hf,hy,_,hc⟩ := prefix_budget (Q := D.kit M) (d := D.coor) (x := x)
    (hm := hm) ho hb hs hd H.cover hg hj.le hw
  exact ⟨hf,H.kit_input hy M,hc hj⟩

theorem StaticBits.scores (H : D.StaticBits a r k) (ho : ∀ i, i ∈ o) (hb : P.box)
    (hs : P.bits b) (hd : 0 < m) (hg : (countedDecision P o b).1 = true)
    (hj : j < outer m (cutBound N (Fintype.card X)))
    (hw : let K := kernel P o b D.coor D.vertices (D.kit M) x hm T
          evolve K.step K.start j w = some s)
    {h : ℕ} (hh : h ≤ N) {S : Stage X M} {p : Fin h → Kit.Deal X M T}
    (hp : evolve ((D.kit M s.x).step hm) (Stage.start x hm) h p = some S)
    (c : Colors X (Cell X M) M) (t : Option (Cell X M)) (q : Trial X M) (i z : X) :
    let V := Fintype.card X
    let B := tableQueryBits V M N m D.labels.labels.card a r k (Fintype.card ι) b
    let A := Kit.clockScoreBits V M N m D.labels.labels.card B
    let Q := D.kit M s.x
    let U := Layer.scale (Kit.α M) (Q.v h) t
    Short A (scoreQ ((Q.atLevel S h).table t) (U/(8*M)) q i z) ∧
    Short A (scoreQ (Q.table S h c) (Q.u h/(8*M)) q i z) := by
  have H' := (H.call (x := x) (hm := hm) ho hb hs hd hg hj hw).2.1
  exact ⟨(H'.layer_score hh S t q i z).2,(H'.carrier_score hh hp c q i z).2⟩

#print axioms StaticBits.call
#print axioms StaticBits.scores
end KiwiLean.R412.Bump.Exact.Tables
