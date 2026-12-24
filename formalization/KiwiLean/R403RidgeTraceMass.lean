import KiwiLean.R403BandTraceMass
import KiwiLean.R403RidgeChart
import KiwiLean.R403LiftedCrossing

/-! # Exact relative trace on each of the four ridge sections

All four lifts use the very same normal plane, codimension-two slice
measure and packet trace. No assertion about their areas is an input.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

open Transfer Transfer.Action Trace

variable {E X ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : Action E μ} {f : E →L[ℝ] ℝ} {l : f.ker →L[ℝ] ℝ}
    {K : Set E} {S : Slab E f.ker ι}

local notation "H" => Lp ℂ 2 μ
local notation "N" => RidgeChart.N f l
local notation "F" => normalSpace a (N : RidgeChart.G f l → E) 0

set_option maxHeartbeats 3200000 in
theorem Slab.band_trace [SeparableSpace H] [CompleteSpace F] {v : F}
    {u : l.ker →L[ℝ] E} (D : PacketData a F v u) (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1)
    (s : D.toTracePackets.system.Seeds) (hk : IsCompact K) (hS : S.tangent = f.ker.subtypeL)
    {P : Set E → H →L[ℂ] H} (hp : ∀ B, MeasurableSet B → IsStarProjection (P B))
    (ht : HasMoments P a.koopman) (Q : LiftedCuts (L := l.ker) P (S.tangent.comp l.ker.subtypeL) s.frame.ideal)
    (z : E) (U : FullNormalPhase a (N : RidgeChart.G f l → E) (N ((RidgeChart.P f l) z))) :
    Q.cut (S.parallelBand l K z) ∈ s.frame.ideal.fin ∧
      s.frame.ideal.tr (Q.cut (S.parallelBand l K z)) = ridgeMass K f l (S.p+z) * U.mass.toReal := by
  have hm := (S.closed_parallelBand l hk.isClosed z).measurableSet
  have hb := RidgeChart.compact_band f l hk S.p z
  have ha := Q.acts _ hm
  have ea : (fun x => P (fibreCut ((S.tangent.comp l.ker.subtypeL) x)
        (S.parallelBand l K z))) =
      fun x => P (translatedBand (RidgeChart.P f l) (RidgeChart.L f l)
        ((RidgeChart.P f l) z) (RidgeChart.band f l K S.p z) x) :=
    funext fun x => congrArg P (RidgeChart.fibre_eq f l hS z x)
  rw [ea] at ha
  rw [← RidgeChart.mass_band]
  exact FullNormalPhase.band_trace D hv s (RidgeChart.inner_N f l) U hp ht (RidgeChart.L f l)
    hb.measurableSet hb.measure_lt_top.ne ha (Q.proj _ hm) (Q.mem _ hm)

end KiwiLean.R403
