import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Continuity of the actual per-cluster unmarked area test. The radius
of C viewed from z is the Hausdorff distance between C and the singleton
{z}, not the distance from z to C. A moving viewing point and a moving
cluster support therefore cause no singularity for soft radial cutoffs.
The area measure and the compact support may both move. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped BoundedContinuousFunction Topology NNReal ENNReal BigOperators
variable {X I : Type*} [MetricSpace X]

def viewRadius (C:NonemptyCompacts X) (x:X):ℝ:=dist C ({x}:NonemptyCompacts X)

/-- Exact calibration with the farthest occupied site; the compact
Hausdorff radius does not accidentally use the nearest site. -/
theorem viewRadius_le_iff (C:NonemptyCompacts X) (x:X) {r:ℝ} (hr:0≤r):
    viewRadius C x≤r ↔ ∀y∈(C:Set X),dist y x≤r:=by
  change hausdorffDist (C:Set X) {x}≤r ↔ _
  constructor
  · intro h y hy
    have H:=infDist_le_hausdorffDist_of_mem (t:={x}) hy
      (hausdorffEDist_ne_top_of_nonempty_of_bounded C.nonempty (singleton_nonempty x) C.isCompact.isBounded Bornology.isBounded_singleton)
    simpa only [infDist_singleton] using H.trans h
  · intro h
    apply hausdorffDist_le_of_mem_dist hr
    · exact fun y hy=>⟨x,mem_singleton _,h y hy⟩
    · intro y hy
      have ey:y=x:=hy
      obtain ⟨z,hz⟩:=C.nonempty
      exact ⟨z,hz,by rw [ey,dist_comm];exact h z hz⟩

def radialCut (ψ:ℝ→ᵇℝ≥0) (C:NonemptyCompacts X):X→ᵇℝ≥0:=
  ψ.compContinuous ⟨viewRadius C,continuous_const.dist NonemptyCompacts.isometry_singleton.continuous⟩

theorem lipschitz_radialCut (ψ:ℝ→ᵇℝ≥0) {k:ℝ≥0} (lip:LipschitzWith k ψ):
    LipschitzWith k (radialCut (X:=X) ψ):=by
  rw [lipschitzWith_iff_dist_le_mul]
  intro C D
  apply (BoundedContinuousFunction.dist_le (mul_nonneg k.2 dist_nonneg)).mpr
  intro x
  exact (lip.dist_le_mul (viewRadius C x) (viewRadius D x)).trans (mul_le_mul_of_nonneg_left (dist_dist_dist_le_left C D _) k.2)

/-- Multiplication by one fixed bounded nonnegative function is Lipschitz
in the actual sup metric, including on a noncompact observation space. -/
theorem lipschitz_fixed_mul (φ:X→ᵇℝ≥0):LipschitzWith (nndist φ 0) (fun f:X→ᵇℝ≥0=>φ*f):=by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  apply (BoundedContinuousFunction.dist_le (mul_nonneg dist_nonneg dist_nonneg)).mpr
  intro x
  have B:=BoundedContinuousFunction.dist_coe_le_dist (f:=φ) (g:=0) x
  change |(φ x:ℝ)-0|≤dist φ 0 at B
  rw [sub_zero] at B
  have cap:((φ x):ℝ)≤dist φ 0:=(le_abs_self _).trans B
  have X:=BoundedContinuousFunction.dist_coe_le_dist (f:=f) (g:=g) x
  calc dist ((φ*f) x) ((φ*g) x)=(φ x:ℝ)*dist (f x) (g x):=by
         change |(φ x:ℝ)*(f x:ℝ)-(φ x:ℝ)*(g x:ℝ)|=(φ x:ℝ)*|(f x:ℝ)-(g x:ℝ)|
         rw [←mul_sub,abs_mul]
         congr 1;exact abs_of_nonneg (show 0≤((φ x):ℝ) from NNReal.coe_nonneg _)
       _ ≤ _:=mul_le_mul cap X dist_nonneg dist_nonneg

variable [MeasurableSpace X] [OpensMeasurableSpace X]

theorem testAgainst_moving {l:Filter I} {μ:I→FiniteMeasure X} {v:FiniteMeasure X}
    (hm:Tendsto μ l (𝓝 v)) {f:I→(X→ᵇℝ≥0)} {g:X→ᵇℝ≥0} (hf:Tendsto f l (𝓝 g)):
    Tendsto (fun i=>(μ i).testAgainstNN (f i)) l (𝓝 (v.testAgainstNN g)):=by
  apply ((FiniteMeasure.continuous_testAgainstNN_eval g).continuousAt.tendsto.comp hm).congr_dist
  have zero:Tendsto (fun i=>dist g (f i)) l (𝓝 0):=by
    simpa only [dist_self] using (tendsto_const_nhds (x:=g)).dist hf
  apply squeeze_zero (fun _=>dist_nonneg) (fun i=>(μ i).testAgainstNN_lipschitz.dist_le_mul g (f i))
  have hmass:Tendsto (fun i=>((μ i).mass:ℝ)) l (𝓝 (v.mass:ℝ)):=
    (NNReal.continuous_coe.tendsto v.mass).comp hm.mass
  simpa only [mul_zero] using hmass.mul zero

/-- Cell weight `φ`, radial visibility window `ψ`, and the finite
cluster's total-area weight `θ`. This functional of the *unlabelled*
compact support and its area is continuous in the exact topologies in
the ordinary conformal measure ensemble theorem. -/
def softOccupation (φ:X→ᵇℝ≥0) (ψ:ℝ→ᵇℝ≥0) (θ:ℝ≥0→ℝ≥0)
    (s:NonemptyCompacts X×FiniteMeasure X):ℝ≥0:=
  θ s.2.mass * s.2.testAgainstNN (φ * radialCut ψ s.1)

theorem continuous_softOccupation (φ:X→ᵇℝ≥0) (ψ:ℝ→ᵇℝ≥0) {k:ℝ≥0}
    (hψ:LipschitzWith k ψ) {θ:ℝ≥0→ℝ≥0} (hθ:Continuous θ):
    Continuous (softOccupation (X:=X) φ ψ θ):=by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply (hθ.continuousAt.comp (FiniteMeasure.continuous_mass.continuousAt.comp continuous_snd.continuousAt)).mul
  exact testAgainst_moving continuous_snd.continuousAt
    ((lipschitz_fixed_mul φ).continuous.continuousAt.comp ((lipschitz_radialCut ψ hψ).continuous.continuousAt.comp continuous_fst.continuousAt))

/-- The order chosen to match finitely many macroscopic clusters plays
no role: the observable sums the separate moving cluster occupations. -/
theorem finite_softOccupation_tendsto {J:Type*} (A:Finset J) (φ:X→ᵇℝ≥0) (ψ:ℝ→ᵇℝ≥0)
    {k:ℝ≥0} (hψ:LipschitzWith k ψ) {θ:ℝ≥0→ℝ≥0} (hθ:Continuous θ) {l:Filter I}
    {s:I→J→NonemptyCompacts X×FiniteMeasure X} {v:J→NonemptyCompacts X×FiniteMeasure X}
    (h:∀j∈A,Tendsto (fun i=>s i j) l (𝓝 (v j))):
    Tendsto (fun i=>∑j∈A,softOccupation φ ψ θ (s i j)) l (𝓝 (∑j∈A,softOccupation φ ψ θ (v j))):=
  tendsto_finsetSum _ (fun j hj=>(continuous_softOccupation φ ψ hψ hθ).continuousAt.tendsto.comp (h j hj))

/-- The selected statistic is a continuous projection of the *ordinary*
joint law of finitely many matched cluster supports and area measures.
No root-conditioned or mass-biased probability law is imported here. -/
theorem weak_law_of_finite_area_family {Ω J:Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (A:Finset J) (select:J→Ω→NonemptyCompacts X×FiniteMeasure X) (sel:∀j∈A,Continuous (select j))
    (φ:X→ᵇℝ≥0) (ψ:ℝ→ᵇℝ≥0) {k:ℝ≥0} (hψ:LipschitzWith k ψ) {θ:ℝ≥0→ℝ≥0} (hθ:Continuous θ)
    {l:Filter I} {w:I→ProbabilityMeasure Ω} {v:ProbabilityMeasure Ω} (weak:Tendsto w l (𝓝 v)):
    let f:=fun ω:Ω=>∑j∈A,softOccupation φ ψ θ (select j ω)
    Tendsto (fun i=>(w i).map f) l (𝓝 (v.map f)):=by
  intro f
  refine ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ weak ?_
  exact continuous_finsetSum _ (fun j hj=>(continuous_softOccupation φ ψ hψ hθ).comp (sel j hj))

#print axioms weak_law_of_finite_area_family
#print axioms viewRadius_le_iff
#print axioms continuous_softOccupation
#print axioms finite_softOccupation_tendsto
end KiwiLean.R404.UnmarkedArea
end
