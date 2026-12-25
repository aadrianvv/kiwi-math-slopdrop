import KiwiLean.R404.Dec25CorridorCommonRoomLimit

/-! Marginal arm probabilities and a one-sided (open-witness) comparison
imply full same-sample indicator convergence. This separates the two
roles of a published fixed annulus theorem: no joint convergence needs
to be provided if its scalar bound and robust lower inclusion are used. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem read_from_lower_and_scalar {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[IsFiniteMeasure μ](A:ℕ→Set Ω)(U:Set Ω)(ma:∀n,MeasurableSet (A n))(mu:MeasurableSet U)
    (lower:∀ᵐ w ∂μ,w∈U → ∀ᶠ n in atTop,w∈A n)
    (scalar:∀ε:ℝ,0<ε→∀ᶠ n in atTop,μ.real (A n)≤μ.real U+ε):
    Tendsto (fun n=>μ.real (errors (A n) U)) atTop (𝓝 0):=by
  let L:=fun n=>U\A n
  have good:∀ᵐ w ∂μ,∀ᶠ n in atTop,(w∈L n ↔ w∈(∅:Set Ω)):=by
    filter_upwards [lower] with w h
    by_cases inside:w∈U
    · filter_upwards [h inside] with n hit;simp [L,hit]
    exact .of_forall fun n=>by simp [L,inside]
  have z:=tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    MeasurableSet.empty (fun n=>mu.diff (ma n)) good
  have z0:Tendsto (fun n=>μ (L n)) atTop (𝓝 0):=by simpa only [measure_empty] using z
  have lost:= (ENNReal.tendsto_toReal_zero_iff (fun n=>measure_ne_top μ (L n))).mpr z0
  apply tendsto_order.mpr
  constructor
  · intro l hl;exact .of_forall fun _=>hl.trans_le measureReal_nonneg
  intro ε ep
  have sp:0<ε/4:=by linarith
  filter_upwards [scalar _ sp,lost.eventually_lt_const sp] with n price miss
  have a:=measureReal_inter_add_sdiff (μ:=μ) (s:=A n) mu (measure_ne_top _ _)
  have b:=measureReal_inter_add_sdiff (μ:=μ) (s:=U) (ma n) (measure_ne_top _ _)
  rw [inter_comm U (A n)] at b
  have pay:μ.real (errors (A n) U)≤μ.real (A n\U)+μ.real (U\A n):=measureReal_union_le .. 
  change μ.real (U\A n)<ε/4 at miss
  linarith only [a,b,pay,miss,price,ep]

#print axioms read_from_lower_and_scalar
end KiwiLean.R404.GPSRoom
end
