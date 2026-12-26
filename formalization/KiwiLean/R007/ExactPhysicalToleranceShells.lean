import KiwiLean.R007.ExactTwoEarlyMarkedLaws
import KiwiLean.R007.ExactShiftedShellPolynomial
/-! Shells on the minimum of the two REAL original low tolerances.
An upper bound on one early survival therefore squares, since the low
row and reversed-column pairs are independent before retaining sizes.
No independence between tolerance and either wing charge is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def toleranceShell (D x y:ℝ):ℕ:=⌊(-(min x y)-D)/2⌋₊
theorem shell_sublevel {D x y:ℝ}{j:ℕ}(H:toleranceShell D x y≤j):
    -(D+2*((j:ℝ)+1))≤x ∧ -(D+2*((j:ℝ)+1))≤y:=by
  let r:=(-(min x y)-D)/2
  have K:r<(⌊r⌋₊:ℝ)+1:=Nat.lt_floor_add_one r
  have J:(⌊r⌋₊:ℝ)≤j:=by exact_mod_cast H
  dsimp only[r] at K J
  constructor
  · linarith only[K,J,min_le_left x y]
  · linarith only[K,J,min_le_right x y]
theorem shell_cost {D x y:ℝ}(p:0<toleranceShell D x y):
    min x y≤-(D+2*(toleranceShell D x y:ℝ)):=by
  let r:=(-(min x y)-D)/2
  have T:0<⌊r⌋₊:=p
  have q:1≤r:=Nat.floor_pos.mp T
  have L:(⌊r⌋₊:ℝ)≤r:=Nat.floor_le (zero_le_one.trans q)
  change min x y≤ -(D+2*(⌊r⌋₊:ℝ)); dsimp only[r] at L ⊢;linarith
def genuineShell {L:ℕ}(lp:0<L)(M D:ℝ)(w:ArrayPair L×ArrayPair L):ℕ:=
  toleranceShell D ((earlyFive lp w.1 w.2).1.1/sqrt M) ((earlyFive lp w.1 w.2).1.2/sqrt M)
def lowAt (M R:ℝ):Set EarlyWingMark:={x| -R≤x.1/sqrt M}
theorem genuine_two_shell_mass (q:Tilt){L:ℕ}(lp:0<L)(M D:ℝ)(j:ℕ):
    ((pairLaw q L).prod (pairLaw q L)) {w|genuineShell lp M D w≤j}≤
    ((earlyLaw q lp) (lowAt M (D+2*((j:ℝ)+1))))^2:=by
  have : IsProbabilityMeasure (earlyLaw q lp):=(Measure.isProbabilityMeasure_map_iff (μ:=pairLaw q L) (f:=earlyTriple lp) (measurable_of_countable _).aemeasurable).mpr inferInstance
  let B:=lowAt M (D+2*((j:ℝ)+1))
  have bm:MeasurableSet B:=measurableSet_le measurable_const (measurable_fst.div_const _)
  let F:=fun w=>Prod.map (earlyTriple lp) (earlyTriple lp) (orientFour w)
  have incl:{w|genuineShell lp M D w≤j}⊆F ⁻¹' (B×ˢB):=by
    intro w wh
    exact shell_sublevel (D:=D) (x:=(earlyFive lp w.1 w.2).1.1/sqrt M)
      (y:=(earlyFive lp w.1 w.2).1.2/sqrt M) wh
  exact (measure_mono incl).trans_eq (by
    rw [(original_early_pair q lp).measure_preimage (bm.prod bm).nullMeasurableSet,Measure.prod_prod,pow_two])
#print axioms genuine_two_shell_mass
end KiwiLean.R007.BlockFourier.MacroBridge
