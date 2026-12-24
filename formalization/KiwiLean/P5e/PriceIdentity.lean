import KiwiLean.P5e.PriceLaw
import KiwiLean.P5e.RestartDPrice
import Mathlib.Topology.MetricSpace.Thickening

/-! A purely local mean-value assumption, at stochastically deterministic
mesh scales inside the exterior, supplies the normalized killed price.
No exit asymptotic or limiting conditioned process is assumed. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory ProbabilityTheory Set Filter Metric KiwiLean.P5d RestartD
open scoped NNReal ENNReal Topology Classical
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (T : VectorD d →L[ℝ] E) (v : E) {f : E → ℝ}

theorem survival_iff (hk : IsClosed K) (hp : ∀ z, z ∉ K ↔ 0 < f z)
    (x : Path d) :
    x ∈ survives T v K 1 ↔ ∀ t ∈ Icc (0:ℝ) 1, 0 < f (path T v x t) := by
  constructor
  · intro hx t ht
    apply (hp _).mp
    intro hy
    exact hx.not_ge ((hit_le (F := target T v K) (x := x) (t := t.toNNReal) hy).trans
      (ENNReal.ofReal_le_ofReal ht.2))
  · intro hx
    by_contra! h
    have hh : hit (target T v K) x ≤ (↑(1:ℝ≥0):ℝ≥0∞) := by
      simpa only [ENNReal.coe_one,ENNReal.ofReal_one] using
        (le_of_not_gt (show ¬ ENNReal.ofReal 1 < hit (target T v K) x from h))
    obtain ⟨s,hs,hy⟩ := (hit_le_iff (target_closed T v hk) x 1).mp hh
    have hu := (hp _).mpr (hx s ⟨s.property,hs⟩)
    unfold path project at hu
    rw [Real.toNNReal_coe] at hu
    exact hu hy

omit [InnerProductSpace ℝ E] in
theorem uniform_radius [ProperSpace E]
    (hk : IsClosed K) (hf : Continuous f) (hp : ∀ z, z ∉ K ↔ 0 < f z) (n : ℕ) :
    ∃ δ > 0, ∀ z, safe f n z → closedBall z δ ⊆ Kᶜ := by
  let A := closedBall (0:E) ((n:ℝ)+1) ∩ {z | ((n:ℝ)+1)⁻¹ ≤ f z}
  have ha : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hf)
  have he : A ⊆ Kᶜ := fun z hz ↦ (hp z).mpr (lt_of_lt_of_le (by positivity) hz.2)
  obtain ⟨δ,hd,hδ⟩ := ha.exists_cthickening_subset_open hk.isOpen_compl he
  refine ⟨δ,hd,fun z hz ↦ (closedBall_subset_cthickening ?_ _).trans hδ⟩
  exact ⟨by rw [mem_closedBall,dist_zero_right]; exact hz.2.le,hz.1.le⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)}

def LocalPrice (B : ProbabilityMeasure (Piece d)) (K : Set E) (f : E → ℝ) :=
  ∀ z : E, ∀ δ > 0, closedBall z δ ⊆ Kᶜ → ∀ N : ℕ, 0 < N →
    (∫ y, gain f δ z y ∂stepMeasure T B N) = 0

variable (hB : BrownianMesh X μ B) (hk : IsClosed K)
    (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hp : ∀ z, z ∉ K ↔ 0 < f z)
    (hm : LocalPrice T B K f)
    (henv : ∀ u : E, ∃ M : Path d → ℝ, Integrable M (Law B) ∧
      ∀ x t, t ∈ Icc (0:ℝ) 1 → ‖f (project T t x - u)‖ ≤ M x)
include hB hk hf hn hp hm henv

theorem price_one :
    (∫ x in survives T v K 1, f (project T 1 x - v) ∂Law B) = f (-v) := by
  obtain ⟨M,hi,hM⟩ := henv v
  choose δ hd hu using uniform_radius hk hf hp
  have hh (n : ℕ) := local_mean T v f hB hf n (δ n)
    (fun z hz ↦ hm z _ (hd n) (hu n z hz))
  have hs := killed_mean hh (clock_exhaust T v f hf) hf hn hd hi hM (path_cont T v)
    (at_clock_meas T v f hf) (survives_known T v hk 1).1 (survival_iff T v hk hp)
  refine hs.trans ((integral_congr_ae (g := fun _ ↦ f (-v)) ?_).trans ?_)
  · filter_upwards [starts B] with x hx
    change f (T (x (0:ℝ).toNNReal) - v) = f (-v)
    rw [Real.toNNReal_zero,hx,map_zero,zero_sub]
  · rw [integral_const,probReal_univ,one_smul]

theorem price_at {p : ℝ} (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K)
    (hhom : ∀ r : ℝ, 0 < r → ∀ z, f (r • z) = r^p*f z)
    (hv : f (-v) = 1) {t : ℝ} (ht : 0 < t) :
    t^(p/2)*(∫ z, f z ∂killed (Law B) (project T) v (survives T v K) t) = 1 :=
  killed_price hB T v hk hsmul hf hhom hv
    (fun u ↦ price_one T u hB hk hf hn hp hm henv) ht

#print axioms price_one
#print axioms price_at
end
end KiwiLean.P5e.Cone.Mesh
