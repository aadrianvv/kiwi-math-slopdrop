import KiwiLean.R033.GaussianFivePieces
import KiwiLean.R033.GaussianCapsEndpoint
import KiwiLean.R033.DriftCharts
/-! For nonzero drift two charts are uniformly inexpensive and only the
two oscillating charts pay stationary-sech persistence. The probability
below concerns the actual shifted iid Gaussian polynomial on the whole line.
It is a lower bound, not a sharp prefactor or a universality assertion. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Filter Real Set KiwiLean.P4b
open scoped ENNReal ProbabilityTheory Topology
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem drift_five_pieces (h:NormalCoeffs a μ) (L:PathLaw stationary) (m:ℕ) {r d c:ℝ}
    (hr:0<r) (hd:0<d) (hc:0≤c) (mass:c≤lowMass μ a (2*m+1) (edgeSet r)):
    c*(driftMass μ a d)^2 * (survival L.samples L.μ (log ((2+r)/r)))^2 ≤
      μ.real {ω|Avoid (kac (2*m+1) (fun i=>2*d-a i ω))}:=by
  let T:=chartStop r
  let p:=survival L.samples L.μ T
  let q:=driftMass μ a d
  let F:=barrierMass μ a (2*m+1) d
  let A:=innerSet T 1;let B:=innerSet T (-1);let C:=outerSet T 1;let D:=outerSet T (-1)
  have od:Odd (2*m+1):=⟨m,by omega⟩
  have pq:=favorable_chart_marginals h d T (2*m)
  have pqP:=chart_marginals h L m (chartStop_nonneg hr) (show (-1:ℝ)^2=1 by norm_num)
  have hp:0≤p:=measureReal_nonneg
  have hq:0≤q:=(driftMass_pos h hd).le
  have ba:q≤F A:=pq.1
  have bc:q≤F C:=pq.2
  have bb:p≤F B:=pqP.1.trans (lowMass_le_barrier hd od _)
  have bd:p≤F D:=pqP.2.trans (lowMass_le_barrier hd od _)
  have be:c≤F (edgeSet r):=mass.trans (lowMass_le_barrier hd od _)
  have bind (s t:Set ℝ):F s*F t≤F (s∪t):=barrierMass_union h od d s t
  have I:q*p≤F (A∪B):=(mul_le_mul ba bb hp measureReal_nonneg).trans (bind A B)
  have O:q*p≤F (C∪D):=(mul_le_mul bc bd hp measureReal_nonneg).trans (bind C D)
  have U:(q*p)*(q*p)≤F ((A∪B)∪(C∪D)):=
    (mul_le_mul I O (mul_nonneg hq hp) measureReal_nonneg).trans (bind _ _)
  have V:((q*p)*(q*p))*c≤F (((A∪B)∪(C∪D))∪edgeSet r):=
    (mul_le_mul U be hc measureReal_nonneg).trans (bind _ _)
  have cover:((A∪B)∪(C∪D))∪edgeSet r=univ:=by simpa only [A,B,C,D,T,Set.union_assoc] using chart_cover hr
  rw [cover] at V
  have final:=V.trans (barrierMass_avoid hd od)
  rw [show (q*p)*(q*p)*c=c*q^2*p^2 by ring] at final
  simpa only [q,p,T,chartStop_log hr] using final

theorem gaussian_nonzero_mean_avoidance_lower (h:NormalCoeffs a μ) (L:PathLaw stationary)
    {d:ℝ} (hd:0<d):∃c:ℝ,0<c ∧ ∀ᶠm:ℕ in atTop,
      let r:ℝ:=(parityMass/16)/((2*m:ℕ)+1)
      c*(survival L.samples L.μ (log ((2+r)/r)))^2 ≤
      μ.real {ω|Avoid (kac (2*m+1) (fun i=>d-a i ω))}:=by
  let v:=d/2
  have hv:0<v:=by dsimp [v];positivity
  have kp:=parityMass_pos
  refine ⟨(parityMass/4)*(driftMass μ a v)^2,mul_pos (div_pos kp (by norm_num)) (pow_pos (driftMass_pos h hv) 2),?_⟩
  filter_upwards [gaussian_edge_mass h] with m edge
  have G:=drift_five_pieces h L m (r:=(parityMass/16)/((2*m:ℕ)+1)) (by positivity) hv
    (div_nonneg kp.le (by norm_num)) edge
  simpa only [show 2*v=d by dsimp [v];ring] using G

#print axioms gaussian_nonzero_mean_avoidance_lower
end KiwiLean.R033
