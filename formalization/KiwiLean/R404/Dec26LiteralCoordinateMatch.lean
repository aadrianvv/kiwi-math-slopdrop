import KiwiLean.R404.Dec26OrderedMatchingProbability
import KiwiLean.R404.Dec26LatticeCloudPadding
import KiwiLean.R404.Dec25CorridorFixedAperture

/-! The two-point padding in CCK (27)--(28) is uniformly separated from
the *uninterpolated original* triangular lattice components. We do not
assume convergence or tightness of a microscopic component count or
an externally supplied bijection. This works in all deterministic finite
domains, for all positive real mesh sequences, and either colour. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Metric Filter MeasureTheory TopologicalSpace RimRead.CCKRoom KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical

theorem listing_length_measurable {Ω E:Type*}[MeasurableSpace Ω][MetricSpace E]
    (K:Ω→Bag (E:=E))(l:∀x,FiniteListing (K x))(s:NonemptyCompacts E){r:ℝ}(p:0<r)
    (sep:∀x,∀C∈K x,r≤dist C s)(m:∀j,Measurable fun x=>dist ((l x).padded s j) s):
    Measurable fun x=>(l x).length:=by
  have gt(j:ℕ):MeasurableSet {x|j<(l x).length}:=by
    have eq:{x|j<(l x).length}={x|0<dist ((l x).padded s j) s}:=by
      ext x
      by_cases hj:j<(l x).length
      · have d:=p.trans_le (sep x _ ((l x).enum ⟨j,hj⟩).property)
        simpa [FiniteListing.padded,hj] using d
      · simp [FiniteListing.padded,hj]
    rw [eq]
    exact measurableSet_lt measurable_const (m j)
  apply measurable_to_countable'
  intro k
  cases k with
  | zero =>
    convert (gt 0).compl using 1
    ext x; change (l x).length = 0 ↔ ¬0<(l x).length; omega
  | succ k =>
    convert (gt k).inter ((gt (k+1)).compl) using 1
    ext x; change (l x).length = k+1 ↔ k<(l x).length ∧ ¬k+1<(l x).length; omega

def cckPad : NonemptyCompacts (ℝ×ℝ) := twoPoint (-1/2,0) (1/2,0)

theorem matched_components_from_padded_coordinates {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[IsFiniteMeasure μ](R:ℕ→ℝ)(rp:∀n,0<R n)(ri:Tendsto R atTop atTop)
    (V:ℕ→Set Site)(vf:∀n,(V n).Finite)(F:ℕ→Ω→Config)(b:Bool)(d:ℝ)
    (K:Ω→CartesianEnsemble)
    (lF:∀n x,FiniteListing (finiteColourBag (R n) (V n) (vf n) (F n x) b d))
    (lK:∀x,FiniteListing (K x))
    (conn:∀x,∀C∈K x,IsPreconnected (C:Set (ℝ×ℝ)))
    (mk:∀j,Measurable fun x=>dist ((lK x).padded cckPad j) cckPad)
    (each:∀j,TendstoInMeasure μ (fun n x=>(lF n x).padded cckPad j) atTop
      (fun x=>(lK x).padded cckPad j)):
    ∀r:ℝ,0<r→Tendsto (fun n=>μ {x|¬matched
      (finiteColourBag (R n) (V n) (vf n) (F n x) b d) (K x) r}) atTop (𝓝 0):=by
  have dist_one:dist ((-1/2,0):ℝ×ℝ) (1/2,0)=1:=by
    norm_num [Prod.dist_eq,Real.dist_eq]
  have sep:∀x,∀C∈K x,(1/4:ℝ)≤dist C cckPad:=by
    intro x C hx
    apply connected_padding_gap C (-1/2,0) (1/2,0) _ (conn x C hx)
    rw [dist_one];norm_num
  have pos:(0:ℝ)<1/4:=by norm_num
  apply matching_in_probability_from_coordinates μ _ K lF lK
    (listing_length_measurable K lK cckPad pos sep mk) cckPad pos _ sep each
  filter_upwards [ri.eventually_ge_atTop (4:ℝ)] with n large
  intro x
  apply actual_bag_padding_gap (rp n)
    ((V n)∩{i|F n x i=b}) ((vf n).subset inter_subset_left) d (-1/2,0) (1/2,0)
  rw [dist_one]
  have hs:2/R n≤1/2:= (div_le_iff₀ (rp n)).mpr (by linarith)
  linarith

#print axioms listing_length_measurable
#print axioms matched_components_from_padded_coordinates
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
