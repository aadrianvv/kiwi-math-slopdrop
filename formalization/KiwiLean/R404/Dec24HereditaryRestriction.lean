import KiwiLean.R404.Dec23GPSHereditaryState
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
/-! Restrict a full quad-crossing state to a continuous, strict-order-
preserving family of tests. This is continuous even if the family does not
exhaust the original quads and the individual crossing indicators are
discontinuous. A native open hit is witnessed locally by an even easier
test in the same open set. Hence a published *joint* ordinary state law
projects jointly, without replacing dependence by separate marginals. -/
noncomputable section
namespace KiwiLean.R404.GPSHereditary
open Set TopologicalSpace MeasureTheory Filter
open scoped Topology
variable {N E : Type*} [TopologicalSpace N] [TopologicalSpace E]
    {r : N → N → Prop} {R : E → E → Prop}

def restrictAlong (e : N → E) (ce : Continuous e) (order : ∀ {a b}, r a b → R (e a) (e b))
    (s : State R) : State r where
  crossed := e ⁻¹' s.crossed
  closed := s.closed.preimage ce
  lower := fun hxy hy => s.lower (order hxy) hy

theorem continuous_restrictAlong [Approximating r] [OpenUpper R] (e : N → E) (ce : Continuous e)
    (order : ∀ {a b}, r a b → R (e a) (e b)) :
    Continuous (restrictAlong e ce order) := by
  apply continuous_generateFrom_iff.mpr
  rintro T (⟨q,rfl⟩|⟨U,op,rfl⟩)
  · exact isOpen_miss (r:=R) (e q)
  · rw [isOpen_iff_forall_mem_open]
    rintro s ⟨q,qu,hitq⟩
    obtain ⟨z,zu,zq⟩ := mem_closure_iff.mp (Approximating.below_approaches (r:=r) q) U op qu
    refine ⟨hit (r:=R) {w | R (e z) w},?_,isOpen_hit (OpenUpper.above_open _),?_⟩
    · rintro b ⟨w,zw,wb⟩
      exact ⟨z,zu,b.lower zw wb⟩
    · exact ⟨e q,order zq,hitq⟩

theorem jointly_restrict_ordinary {ι : Type*} {l : Filter ι} [Approximating r] [OpenUpper R]
    [MeasurableSpace (State R)] [MeasurableSpace (State r)]
    [OpensMeasurableSpace (State R × State R)] [BorelSpace (State r × State r)]
    (e : N → E) (ce : Continuous e) (order : ∀ {a b}, r a b → R (e a) (e b))
    (p : ι → ProbabilityMeasure (State R × State R)) (u : ProbabilityMeasure (State R × State R))
    (lim : Tendsto p l (𝓝 u)) :
    Tendsto (fun n => (p n).map (fun xy => (restrictAlong e ce order xy.1, restrictAlong e ce order xy.2))) l
      (𝓝 (u.map (fun xy => (restrictAlong e ce order xy.1, restrictAlong e ce order xy.2)))) := by
  have C := continuous_restrictAlong e ce order
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous p u lim
    ((C.comp continuous_fst).prodMk (C.comp continuous_snd))
#print axioms continuous_restrictAlong
#print axioms jointly_restrict_ordinary
end KiwiLean.R404.GPSHereditary
