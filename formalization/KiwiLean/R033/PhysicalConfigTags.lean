import KiwiLean.R033.PhysicalRawTagWall
import KiwiLean.R033.DyadConfiguredWeights
/-! One shared tuple of marks indexes all four physical Gaussian
readouts: one tag for each end block and just ONE for the middle,
irrespective of the sign or reciprocal used by a channel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
theorem true_four_config_barrier (F:FBM.{0} (1/2)){n:ℕ}(hn:Even n)(z:Fin 3→DyadicWorld F)
    (matchP:∀u:Fin 3,∀i,fullPrimitiveMatch F (2^i) (z u i))
    (global:∀x:ℝ,(kac (n+1) (degreeAssembly F n z)).eval x≤0)
    (v:KacTag (2*(n/4))→ℝ)(vp:∀i,0<v i)(c:KacTag (2*(n/4))→Option ℕ)
    (eq:∀i,dyadBin (v i) (originalTagMark F n z i)=c i)(S:Fin 4→Set ℝ):
    z ∈ coupledFour F (fun i y=>(y i).1) (2*(n/4)) S
      (fun a t=>sharpAdded univ (fun i=>3*v i) (tagCenter (2*(n/4))) a t+
        sharpAdded (selectedLevels c) (levelUpper v c) (tagCenter (2*(n/4))) a t):=by
  intro i t ht
  exact (true_four_raw_wall F hn z matchP global S i t ht).trans
    (dyad_configured_wall (originalTagMark F n z) v vp c eq (tagCenter (2*(n/4))) i t)
#print axioms true_four_config_barrier
end KiwiLean.R033
