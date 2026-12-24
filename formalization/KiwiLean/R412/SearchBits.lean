import KiwiLean.R412.VertexBits
import KiwiLean.R412.ClockSearch

/-!
# R412: real witness to a passing clock at polynomial bit precision

The exact linear minimizer and its basic-vertex encoding are now
obtained for any bounded rational input LP. The proof of existence
does not give a polynomial-time LP algorithm. The search uses the
bounded number of oracle calls from the earlier modules. No cut
from the exponentially large unobserved family is enumerated.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Adaptive

def solutionBits (m n s A : ℕ) :=
  vertexBits m n s + (vertexBits m n s + denominator m A)*(outer m A * inner m A)

theorem solution_bits (m n s A : ℕ) :
    let L := 2^vertexBits m n s
    L * (L*denominator m A)^(outer m A * inner m A) ≤ 2^solutionBits m n s A := by
  intro L
  rw [solutionBits,pow_add,pow_mul (2:ℕ) (vertexBits m n s + denominator m A),pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) _)

def Precision {m : ℕ} (x : Point m) (b : ℕ) :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^b ∧ ∀ i, ∃ z : ℤ, |z| ≤ 2^(b+1) ∧ x i * d = z

theorem precision {m n s A : ℕ} {x : Point m} (hb : ∀ i, |x i| ≤ 2)
    (hx : Encoded x ((2^vertexBits m n s)*(2^vertexBits m n s*denominator m A)^
      (outer m A * inner m A))) :
    Precision x (solutionBits m n s A) := by
  obtain ⟨d,hd,hd',hz⟩ := (hx.mono (solution_bits m n s A)).numerators hb
  refine ⟨d,hd,hd',fun i => ?_⟩
  obtain ⟨z,hu,hz⟩ := hz i
  refine ⟨z,hu.trans ?_,hz⟩
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd') (by norm_num)

end KiwiLean.R412.Adaptive

namespace KiwiLean.R412.Bump.Clock
open Adaptive

variable {X I S Y ι : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace Y]
  [Fintype ι] {M N m b : ℕ} {P : System ι m} {d : Coordinates X m} {vertices : List X}
  {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}

theorem exact_clock_search (hbox : P.box) (hbits : P.bits b)
    (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i) (hw : d.Witness w scales f N)
    (hm : 0 < m) :
    ∃ lp, LinearOracle P.feasible lp ∧ (∀ c, P.basic (lp c)) ∧
    ∀ plan : S → Point m → History X M, ValidPlan I N P.feasible d vertices plan →
    ∀ (next : S → Point m → Probe X N → S) (s : S),
    let A := cutBound N (Fintype.card X)
    ∃ t z, ∃ C : Clock X I M N m,
      search lp (attempt N d vertices plan next) A (outer m A) s (lp (fun _ => 0)) = some (t,z) ∧
      P.feasible z ∧ Precision z (solutionBits m (Fintype.card ι) b A) ∧
      C.coor = d ∧ C.vertices = vertices ∧ C.values = z ∧ C.Input ∧ C.Complete (plan t z) ∧
      (∀ x y, pdist ((plan t z).previous 0) x y = 0) ∧ C.Passing (plan t z) := by
  obtain ⟨x,hx⟩ := rational_feasible P.row P.rhs w hbase
  obtain ⟨lp,H,hv⟩ := hbox.basic_oracle (x := x) hx
  refine ⟨lp,H,hv,fun plan hg next s => ?_⟩
  intro A
  have hdata (z : Point m) (hz : P.feasible z) : PathData d vertices N z := by
    obtain ⟨C,hd,hv,he,_⟩ := hg s z hz
    rw [← hd,← hv,← he]
    exact C.data
  obtain ⟨t,z,hs,hz,henc,hpass⟩ := Coordinates.probe_search_encoded P.row P.rhs
    (fun _ h => h) hbase hw (hdata _ (H.feasible (fun _ => 0))).complete
    (fun z hz => (hdata z hz).positive) H hm
    (show 0 < 2^vertexBits m (Fintype.card ι) b by positivity) (fun c => (hv c).encoded hbits)
    (fun s z => probes (N := N) (plan s z)) next s
  obtain ⟨C,hd,hv',he,hc,hW,h0⟩ := hg t z hz
  refine ⟨t,z,C,hs,hz,precision (hbox z hz) henc,hd,hv',he,hc,hW,h0,fun q hq => ?_⟩
  rw [hd,he]
  exact hpass q hq

end KiwiLean.R412.Bump.Clock
