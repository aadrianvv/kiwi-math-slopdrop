import KiwiLean.R403NormalLifts
import KiwiLean.R403RidgePhaseJump
import KiwiLean.R403NormalPackets
import KiwiLean.R403ConditionalInvariants
import KiwiLean.R403ContinuousKoopman
import KiwiLean.R403ActualRelativeSeeds

/-! # The common relative trace for the ridge comparison

All data other than the transverse compactness estimate are obtained
from the actual stationary realization. The probability vacuum, the
normal-invariant packet system, the countable seeds, the shifted cuts
and the lift of M belong to the same representation.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

open Transfer Transfer.Action Trace

variable {E X ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace X] {μ : Measure X}
    {f : E →L[ℝ] ℝ}

local notation "H" => Lp ℂ 2 μ

structure RidgePacket (a : Action E μ) (S : Slab E f.ker ι)
    (l : f.ker →L[ℝ] ℝ) (P : Set E → H →L[ℂ] H) (M : E → H →L[ℂ] H) where
  v : normalSpace a (RidgeChart.N f l : RidgeChart.G f l → E) 0
  vac : ∀ᵐ ω ∂μ, (v : H) ω = 1
  data : PacketData (L := l.ker) a (normalSpace a (RidgeChart.N f l : RidgeChart.G f l → E) 0) v
    ((2 * π) • (S.tangent.comp l.ker.subtypeL : l.ker →L[ℝ] E))
  seeds : data.toTracePackets.system.Seeds
  cuts : LiftedCuts (L := l.ker) P (S.tangent.comp l.ker.subtypeL) seeds.frame.ideal
  R : EndSec l.ker H
  acts : Acts R (fun x => M (S.p + S.tangent x))
  proj : IsStarProjection R
  mem : R ∈ data.toTracePackets.alg

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] {a : Action E μ} {k : Kernel E X} {K : Set E} {ρ : Measure E}
    [ρ.IsAddHaarMeasure] {γ : ℝ} {S : Slab E f.ker ι} {l : f.ker →L[ℝ] ℝ}

local notation "N" => RidgeChart.N f l
local notation "F₀" => normalSpace a (N : RidgeChart.G f l → E) 0

set_option maxHeartbeats 3200000 in
theorem Transfer.Action.Realization.ridge_packet [SeparableSpace H]
    {M B : E → H →L[ℂ] H} {P : Set E → H →L[ℂ] H}
    (d : a.Realization k K ρ B M P γ) (hS : S.tangent = f.ker.subtypeL) :
    Nonempty (RidgePacket a S l P M) := by
  let t : l.ker →L[ℝ] E := S.tangent.comp l.ker.subtypeL
  have ht : t = RidgeChart.J f l := by dsimp only [t]; rw [hS]; rfl
  have hi (x : l.ker) : ‖t x‖ = ‖x‖ := by rw [ht]; rfl
  have res (y : E) : ∃ h : RidgeChart.G f l, y - t (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := l.ker) (F := E) t y) = N h := by
    refine ⟨RidgeChart.P f l y,?_⟩
    rw [ht]
    exact sub_eq_iff_eq_add'.mpr (RidgeChart.split f l y).symm
  have inv (x : F₀) (h : RidgeChart.G f l) :
      ∀ᵐ ω ∂μ, (x : H) (a.τ (N h) ω) = (x : H) ω := by
    simpa [normalWeight] using (normalSpace_iff a (N : RidgeChart.G f l → E) 0 x).mp x.2 h
  obtain ⟨_,v,hv,⟨D⟩⟩ := normal_packet_data (L := l.ker) a (N : RidgeChart.G f l → E)
    ((2 * π) • t) (a.continuous_koopman d.continuous_action)
  obtain ⟨s⟩ := D.relative_seeds (L := l.ker) (N : RidgeChart.G f l → E) hv inv res hi d.projections d.moments
  obtain ⟨⟨Q⟩,R,hR,hrp,hrm⟩ := d.normal_lifts (L := l.ker) (N : RidgeChart.G f l → E) D s inv res S.p
  exact ⟨⟨v,hv,D,s,Q,R,hR,hrp,hrm⟩⟩

end KiwiLean.R403
