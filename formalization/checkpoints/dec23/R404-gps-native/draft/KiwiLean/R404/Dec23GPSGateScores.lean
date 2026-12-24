import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Instances.Real.Lemmas

/-! Physical terminal gates can be sublevels of any nonnegative continuous
function (in particular the distance to a fixed compact chart side).
Hausdorff matching alone implies regular-level incidence stabilization,
also for sides that have positive area or no smooth boundary. -/
noncomputable section
open Real Filter Metric TopologicalSpace Set
open scoped Topology Classical
namespace KiwiLean.R404.GPSGate
variable {X I K:Type*} [MetricSpace X]
def score (f:X→ℝ) (cf:Continuous f) (C:NonemptyCompacts X):ℝ:=
  infDist (0:ℝ) ((C.map f cf):Set ℝ)
theorem continuous_score (f:X→ℝ) (cf:Continuous f):Continuous (score f cf):=
  (NonemptyCompacts.lipschitz_infDist (α:=ℝ)).continuous.comp (continuous_const.prodMk cf.nonemptyCompacts_map)
theorem fired (f:X→ℝ) (cf:Continuous f) (nn:∀x,0≤f x) (t:ℝ) (C:NonemptyCompacts X):
    score f cf C<t ↔ ∃x∈(C:Set X), f x<t:=by
  rw [score,infDist_lt_iff (C.map f cf).nonempty]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,lt⟩
    exact ⟨x,hx,by simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (nn x)] using lt⟩
  · rintro ⟨x,hx,lt⟩;exact ⟨f x,⟨x,hx,rfl⟩,by simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (nn x)] using lt⟩
theorem center_gates {Y:Type*} {l:Filter K} [Finite I] {J:Type*} [Finite J]
    (loc:K→Y→X) (sites:K→J→Set Y) (C:K→J→NonemptyCompacts X) (A:J→NonemptyCompacts X)
    (literal:∀ᶠ n in l,∀j,(C n j:Set X)=loc n '' sites n j)
    (move:∀j,Tendsto (fun n=>C n j) l (𝓝 (A j)))
    (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (nn:∀i x,0≤f i x) (t:I→ℝ)
    (reg:∀i j,score (f i) (cf i) (A j)≠t i):
    ∀ᶠ n in l,∀i j,({x:Y|f i (loc n x)<t i}∩sites n j).Nonempty ↔ score (f i) (cf i) (A j)<t i:=by
  apply Filter.eventually_all.mpr;intro i;apply Filter.eventually_all.mpr;intro j
  have lim:=((continuous_score _ (cf i)).tendsto (A j)).comp (move j)
  have decide:∀ᶠ n in l,score (f i) (cf i) (C n j)<t i ↔ score (f i) (cf i) (A j)<t i:=by
    rcases (reg i j).lt_or_gt with lo|hi
    · exact (lim.eventually_lt tendsto_const_nhds lo).mono (fun _ z=>iff_of_true z lo)
    · exact (tendsto_const_nhds.eventually_lt lim hi).mono (fun _ z=>iff_of_false z.not_gt hi.not_gt)
  filter_upwards [literal,decide] with n physical H
  rw [←H,fired _ (cf i) (nn i),physical j]
  exact ⟨fun ⟨x,yes,mem⟩=>⟨loc n x,⟨x,mem,rfl⟩,yes⟩,fun ⟨_,⟨x,mem,rfl⟩,yes⟩=>⟨x,yes,mem⟩⟩

#print axioms center_gates
end KiwiLean.R404.GPSGate
