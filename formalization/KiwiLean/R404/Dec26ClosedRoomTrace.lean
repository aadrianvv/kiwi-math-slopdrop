import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! A chart limit on closed physical rooms, including the boundary. The
test points of one mesh are not assumed to be admissible on any other.
Uniform equicontinuity on the moving, rescaled rooms and native
convergence of all moving evaluations suffice. -/
namespace KiwiLean.R404.Triangular.Drive.FlatTrace
open Set Filter Metric
open scoped Topology Classical
noncomputable section

structure RoomCharts (K : Set ℂ) where
  room : ℕ → Set ℂ
  read : ℕ → ℂ → ℂ
  approximate : ∀ x∈K, ∃ z : ℕ→ℂ, (∀ᶠ n in atTop,z n∈room n) ∧ Tendsto z atTop (𝓝 x)
  converge : ∀ x∈K, ∀ z : ℕ→ℂ, (∀ᶠ n in atTop,z n∈room n) → Tendsto z atTop (𝓝 x) →
    ∃ b : ℂ, Tendsto (fun n => read n (z n)) atTop (𝓝 b)
  modulus : ∀ ε:ℝ, 0<ε → ∃ δ:ℝ, 0<δ ∧ ∀ᶠ n in atTop,
    ∀ x∈room n, ∀ y∈room n, dist x y<δ → dist (read n x) (read n y)<ε

namespace RoomCharts
variable {K : Set ℂ} (C : RoomCharts K)

def sample (x : ℂ) (hx:x∈K) : ℕ → ℂ := (C.approximate x hx).choose
theorem sample_in (x : ℂ) (hx:x∈K) : ∀ᶠ n in atTop,C.sample x hx n∈C.room n :=
  (C.approximate x hx).choose_spec.1
theorem sample_limit (x : ℂ) (hx:x∈K) : Tendsto (C.sample x hx) atTop (𝓝 x) :=
  (C.approximate x hx).choose_spec.2

def trace (x : ℂ) := if hx : x∈K then limUnder atTop (fun n => C.read n (C.sample x hx n)) else 0

theorem sample_trace (x : ℂ) (hx:x∈K) :
    Tendsto (fun n => C.read n (C.sample x hx n)) atTop (𝓝 (C.trace x)) := by
  simp only [trace,hx,dite_true]
  exact tendsto_nhds_limUnder (C.converge x hx _ (C.sample_in x hx) (C.sample_limit x hx))

theorem moving {x : ℂ} (hx : x∈K) {z : ℕ→ℂ}
    (mem : ∀ᶠ n in atTop,z n∈C.room n) (lim : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => C.read n (z n)) atTop (𝓝 (C.trace x)) := by
  apply (C.sample_trace x hx).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ,dp,est⟩ := C.modulus _ ep
  have t := ((C.sample_limit x hx).dist lim).eventually
    (gt_mem_nhds (show dist x x<δ by simpa only [dist_self] using dp))
  filter_upwards [est,C.sample_in x hx,mem,t] with n ok h m near
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using ok _ h _ m near

theorem continuous_trace : ContinuousOn C.trace K := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε ep
  obtain ⟨δ,dp,est⟩ := C.modulus _ (half_pos ep)
  refine ⟨δ,dp,?_⟩
  intro y hy near
  have ev := ((C.sample_limit y hy).dist (C.sample_limit x hx)).eventually (gt_mem_nhds near)
  apply lt_of_le_of_lt _ (half_lt_self ep)
  apply le_of_tendsto ((C.sample_trace y hy).dist (C.sample_trace x hx))
  filter_upwards [est,ev,C.sample_in y hy,C.sample_in x hx] with n ok d p q
  exact (ok _ p _ q d).le

#print axioms moving
#print axioms continuous_trace
end RoomCharts
end
end KiwiLean.R404.Triangular.Drive.FlatTrace


