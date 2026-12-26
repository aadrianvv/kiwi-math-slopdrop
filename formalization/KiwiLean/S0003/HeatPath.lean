import KiwiLean.S0003.HeatMoment
import KiwiLean.S0003.InitialMiss

/-! A continuous Markov path with deterministic-time transition
density. The only quantitative assumptions on the ambient kernel
are a Gaussian upper bound and the volume-growth upper bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Rayleigh

variable {M Ω : Type*} [PseudoMetricSpace M] [m : MeasurableSpace M] [MeasurableSpace Ω]

abbrev history (X : Ω → ℝ → M) (q : ℝ) : MeasurableSpace Ω :=
  ⨆ t ∈ Icc (0:ℝ) q, m.comap fun ω => X ω t

/-- A deterministic-time Markov formula, tested on a continuous
function of both the old and new states. Paths are continued to
negative times merely to match the ambient coverage definitions. -/
structure HeatPath (μ : Measure Ω) (X : Ω → ℝ → M) (ν : Measure M) (x : M)
    (β : ℕ) (A B b : ℝ) where
  dim : 0 < β
  heat_nn : 0 ≤ A
  volume_nn : 0 ≤ B
  exponent : 0 < b
  path : ∀ ω, Continuous (X ω)
  meas : ∀ t, Measurable fun ω => X ω t
  k : ℝ → M → M → ℝ
  vol : ∀ z s, 0 < s → ν.real (Metric.ball z s) ≤ B*s^(β+2)
  heat : ∀ t ∈ Ioc (0:ℝ) 2, ∀ u v, k t u v ≤ heatEnvelope (β+2) A b t (dist v u)
  initial : ∀ t ∈ Ioc (0:ℝ) 2, ∀ S : Set M, MeasurableSet S →
    μ.real {ω | X ω t ∈ S} = ∫ y in S, k t x y ∂ν
  markov : ∀ q ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioc q (q+1), ∀ E, MeasurableSet[history X q] E →
    ∀ f : M × M → ℝ, Continuous f →
    IntegrableOn (fun ω => f (X ω q,X ω t)) E μ ∧
    IntegrableOn (fun ω => ∫ y, f (X ω q,y) * k (t-q) (X ω q) y ∂ν) E μ ∧
    (∫ ω in E, f (X ω q,X ω t) ∂μ) =
      ∫ ω in E, (∫ y, f (X ω q,y) * k (t-q) (X ω q) y ∂ν) ∂μ

namespace HeatPath

variable [OpensMeasurableSpace M]

omit [MeasurableSpace Ω] in
lemma adapted {X : Ω → ℝ → M} {q : ℝ} (z : M) (r : ℝ) {s : Finset ℝ}
    (win : ∀ p ∈ s, p ∈ Icc (0:ℝ) 1) (hq : q ∈ s) :
    MeasurableSet[history X q] (early (visit (Function.swap X) z r) s q) := by
  have B (p : ℝ) (hp : p ∈ Icc (0:ℝ) q) :
      MeasurableSet[history X q] (visit (Function.swap X) z r p) := by
    have H : Measurable[history X q] (fun ω => X ω p) :=
      (comap_measurable _).mono (le_iSup₂_of_le p hp le_rfl) le_rfl
    exact H Metric.isOpen_ball.measurableSet
  refine (B q ⟨(win q hq).1,le_rfl⟩).diff
    (MeasurableSet.biUnion (s.filter (· < q)).countable_toSet fun p hp => ?_)
  obtain ⟨hp,hpq⟩ := Finset.mem_filter.mp hp
  exact B p ⟨(win p hp).1,hpq.le⟩

variable {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ → M}
    {ν : Measure M} [IsFiniteMeasure ν] {x : M} {β : ℕ} {A B b : ℝ}
    (W : HeatPath μ X ν x β A B b)

include W in
theorem increments (z : M) (r : ℝ) :
    ScanMoment μ X (momentCoeff (β+2) A B b) z r := by
  intro s win q hq t ht
  let E := early (visit (Function.swap X) z (2*r)) s q
  obtain ⟨I,J,L⟩ := W.markov q (win q hq) t ht E (adapted z (2*r) win hq)
    (fun p => dist p.2 p.1 ^ 2) ((continuous_snd.dist continuous_fst).pow 2)
  refine ⟨I,?_⟩
  apply L.le.trans
  have R : t-q ∈ Ioc (0:ℝ) 2 := ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩
  have H := integral_mono J (integrable_const _) (fun ω => heat_moment ν (X ω q)
    R.1 W.heat_nn W.volume_nn W.exponent (W.vol _) (W.heat _ R _))
  rwa [setIntegral_const,smul_eq_mul,mul_comm (μ.real E)] at H

end HeatPath
end Rayleigh
end KiwiLean.S0003
