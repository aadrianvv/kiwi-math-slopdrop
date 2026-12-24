import KiwiLean.R412.LPOracle
import KiwiLean.R412.SearchBits

/-! # The adaptive clock with the executable rational LP oracle

This removes the choice of a linear optimizer from the clock algorithm.
The probe enumeration and geometric data are supplied explicitly. In
particular, the executable kernel does not use a classically chosen
carrier seed or a finitely supported enumeration chosen by quotient choice.
This file does not assert an end-to-end bit complexity bound.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Bump.Clock
open Adaptive
namespace ExactClock

variable {X I S Y ι : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace Y]
  [Fintype ι] [DecidableEq ι] {M N m b : ℕ} {P : System ι m}
  {d : Coordinates X m} {vertices : List X}
  {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}

def run (P : System ι m) (order : List ι) (b N : ℕ) (d : Coordinates X m)
    (vertices : List X) (lists : S → Point m → List (Probe X N))
    (next : S → Point m → Probe X N → S) (s : S) : Option (S × Point m) :=
  let A := cutBound N (Fintype.card X)
  let lp := ExactLP.oracle P order b
  search lp (d.scan vertices lists next) A (outer m A) s (lp (fun _ => 0))

theorem run_spec {order : List ι} (ho : ∀ i, i ∈ order) (hbox : P.box) (hbits : P.bits b)
    (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i) (hw : d.Witness w scales f N)
    (hm : 0 < m) (plan : S → Point m → History X M)
    (hg : ValidPlan I N P.feasible d vertices plan)
    (lists : S → Point m → List (Probe X N))
    (covers : ∀ s z q, q ∈ probes (N := N) (plan s z) → q ∈ lists s z)
    (next : S → Point m → Probe X N → S) (s : S) :
    let A := cutBound N (Fintype.card X)
    ∃ t z, ∃ C : Clock X I M N m,
      run P order b N d vertices lists next s = some (t,z) ∧
      P.feasible z ∧ Precision z (solutionBits m (Fintype.card ι) b A) ∧
      C.coor = d ∧ C.vertices = vertices ∧ C.values = z ∧ C.Input ∧ C.Complete (plan t z) ∧
      (∀ x y, pdist ((plan t z).previous 0) x y = 0) ∧ C.Passing (plan t z) := by
  intro A
  obtain ⟨x,hx⟩ := rational_feasible P.row P.rhs w hbase
  obtain ⟨H,_,hbitsOracle⟩ := ExactLP.oracle_spec ho hbox hbits hx
  have hdata (z : Point m) (hz : P.feasible z) : PathData d vertices N z := by
    obtain ⟨C,hd,hv,he,_⟩ := hg s z hz
    rw [← hd,← hv,← he]
    exact C.data
  obtain ⟨t,z,hs,hz,henc,hpass⟩ := Coordinates.probe_search_encoded P.row P.rhs
    (fun _ h => h) hbase hw (hdata _ (H.feasible (fun _ => 0))).complete
    (fun z hz => (hdata z hz).positive) H hm
    (show 0 < 2^vertexBits m (Fintype.card ι) b by positivity) hbitsOracle
    lists next s
  obtain ⟨C,hd,hv',he,hc,hW,h0⟩ := hg t z hz
  refine ⟨t,z,C,hs,hz,precision (hbox z hz) henc,hd,hv',he,hc,hW,h0,fun q hq => ?_⟩
  rw [hd,he]
  exact hpass q (covers t z q hq)

#print axioms run_spec

end ExactClock
end KiwiLean.R412.Bump.Clock
