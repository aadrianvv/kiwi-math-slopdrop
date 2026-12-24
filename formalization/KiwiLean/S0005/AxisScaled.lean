import KiwiLean.S0005.AxisIntegrable
import KiwiLean.S0005.AxisScale

/-! S0005. The Euclidean Brownian law supplies the scaling and
integrability hypotheses for scalar reconstruction. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {d : ℕ} {e : Space d} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ → Ω → Space d}
omit [IsProbabilityMeasure μ] in
private theorem fixed {f : ℝ → Ω → ℂ} (h : Measurable (Function.uncurry f)) (s : ℝ) :
    Measurable (f s) := h.comp (measurable_const.prodMk measurable_id)

theorem Brownian.occupationBounds (h : Brownian μ W) (p : Heat e) (l : Test) (a : Mode) :
    PowerBounds μ (fun t => (obs e W t).occ l a) := by
  intro m
  let ν := volume.restrict (Icc (0:ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  have hf := (h.valueBounds p l a).on_unit ((value_meas e l a).comp h.measurable) m
  have hf1 := (h.valueBounds p l a).on_unit ((value_meas e l a).comp h.measurable) 1
  let g (ω : Ω) := ∫ s, ‖value e l a (W s ω)‖ ^ m ∂ν
  have hg : Integrable g μ := hf.integral_prod_right
  refine ⟨∫ ω, g ω ∂μ, fun t ht => ?_⟩
  let f (ω : Ω) := ‖(obs e W t).occ l a ω‖ ^ m
  have hm : Measurable f := by
    have hu : Measurable ((obs e W t).occ l a) :=
      fixed (f := fun u => (obs e W u).occ l a) (occ_meas e h.measurable l a) t
    exact hu.norm.pow_const _
  have hb : ∀ᵐ ω ∂μ, f ω ≤ g ω := by
    filter_upwards [hf.prod_left_ae, hf1.prod_left_ae] with ω hi hi1
    have hj : Integrable (fun s => ‖value e l a (W s ω)‖) ν := by simpa [ν] using hi1
    have hl : ‖(obs e W t).occ l a ω‖ ≤ ∫ s, ‖value e l a (W s ω)‖ ∂ν := by
      rw [obs_occ]
      refine (norm_integral_le_integral_norm (fun s => value e l a (W s ω))).trans ?_
      apply integral_mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hj
    exact (pow_le_pow_left₀ (norm_nonneg _) hl m).trans
      ((convexOn_pow m).map_integral_le (continuousOn_pow m) isClosed_Ici
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hj hi)
  have hi : Integrable f μ := by
    refine hg.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f ω by unfold f; positivity)]
  exact ⟨hi,integral_mono_ae hi hg hb⟩

theorem Brownian.prodBounds (h : Brownian μ W) (p : Heat e) (I : List Factor) :
    PowerBounds μ (fun s ω => Jet.prod (obs e W s) I ω) := by
  induction I with
  | nil =>
    intro m
    exact ⟨1, fun _ _ => by simp [Jet.prod]⟩
  | cons i I ih =>
    simp only [Jet.prod,List.map_cons,List.prod_cons]
    exact (h.occupationBounds p i.1 i.2).mul ih (occ_meas e h.measurable i.1 i.2)
      (prod_meas e h.measurable I)

theorem Brownian.rawBounds (h : Brownian μ W) (p : Heat e) (l : Test) (a : Mode) (I : List Factor) :
    PowerBounds μ (fun s => (obs e W s).raw l a I) := by
  have b : PowerBounds μ (fun s ω => (obs e W s).endpoint l a ω) := by
    simp_rw [obs_endpoint]
    exact h.valueBounds p l a
  have m : Measurable (fun x : ℝ × Ω => (obs e W x.1).endpoint l a x.2) := by
    simp_rw [obs_endpoint]
    exact (value_meas e l a).comp h.measurable
  exact b.mul (h.prodBounds p I) m (prod_meas e h.measurable I)

theorem Brownian.occ_mem (h : Brownian μ W) (p : Heat e) (l : Test) (a : Mode)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : MemLp ((obs e W s).occ l a) 4 μ := by
  simpa using (h.occupationBounds p l a).mem (occ_meas e h.measurable l a)
    (m:=4) (by decide) hs

theorem Brownian.val_mem (h : Brownian μ W) (p : Heat e) (l : Test) (a : Mode)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : MemLp (fun ω => value e l a (W s ω)) 4 μ := by
  simpa using (h.valueBounds p l a).mem ((value_meas e l a).comp h.measurable)
    (m:=4) (by decide) hs

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem occ_bar (W : ℝ → Ω → Space d) (e : Space d) (l : Test) (i : Mode) (ω : Ω) :
    (obs e W 1).occ l i.bar ω = star ((obs e W 1).occ l i ω) := by
  rw [obs_occ,obs_occ,Complex.star_def,←integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp [value,val,Mode.bar,wave_neg]

theorem Brownian.scaled (h : Brownian μ W) (p : Heat e) :
    Scaled μ (radius W) (direction e W) where
  radius := Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  axis := Filter.Eventually.of_forall (fun _ => (proj_bound _ _).trans_eq p.unit)
  nonzero := (h.nonzero p zero_lt_one le_rfl).mono
    (fun _ hn => pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  conjU i := Filter.Eventually.of_forall (occ_bar W e .one i)
  conjV i := Filter.Eventually.of_forall (occ_bar W e .axis i)
  conjW i := Filter.Eventually.of_forall (occ_bar W e .belt i)
  terminal l i := by
    change MemLp (fun ω => (obs e W 1).endpoint l i ω) 4 μ
    simp_rw [obs_endpoint]
    exact h.val_mem p l i ⟨zero_le_one,le_rfl⟩
  occU i := h.occ_mem p .one i ⟨zero_le_one,le_rfl⟩
  occV i := h.occ_mem p .axis i ⟨zero_le_one,le_rfl⟩
  occW i := h.occ_mem p .belt i ⟨zero_le_one,le_rfl⟩
  raw_mem l a I s hs := by
    simpa using (h.rawBounds p l a I).mem (raw_meas e h.measurable l a I) (m:=2) (by decide) hs
  raw_prod l a I :=
    (memLp_two_iff_integrable_sq_norm (raw_meas e h.measurable l a I).aestronglyMeasurable).mpr
      ((h.rawBounds p l a I).on_unit (raw_meas e h.measurable l a I) 2)
  scale := h.scale e

#print axioms Brownian.scaled
end KiwiLean.S0005.Axis.Polar
