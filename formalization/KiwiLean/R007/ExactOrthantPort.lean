import KiwiLean.R007.ExactOrthantUnique
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Bracket the mass of a limiting orthant by slightly larger closed
orthants. This avoids assumptions about atoms on the three faces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal NNReal Topology

theorem finite_open_bound {A : Filter ℕ} [A.NeBot] {μ : ℕ → FiniteMeasure LowTriple} {ν : FiniteMeasure LowTriple}
    (conv : Tendsto μ A (𝓝 ν)) {U F : Set LowTriple}
    (op : IsOpen U) (sub : U ⊆ F) (fm : MeasurableSet F) {l : ℝ≥0∞}
    (mass : Tendsto (fun n => (μ n).toMeasure F) A (𝓝 l)) :
    ν.toMeasure U ≤ l := by
  have total : Tendsto (fun n => (μ n).toMeasure univ) A (𝓝 (ν.toMeasure univ)) := by
    simpa only [Function.comp_def,FiniteMeasure.ennreal_mass] using
      (ENNReal.continuous_coe.tendsto _).comp conv.mass
  have comp : Tendsto (fun n => (μ n).toMeasure Fᶜ) A (𝓝 (ν.toMeasure univ - l)) := by
    simp_rw [measure_compl fm (measure_ne_top _ _)]
    exact (ENNReal.tendsto_sub (.inl (measure_ne_top _ _))).comp (total.prodMk_nhds mass)
  have bound : ν.toMeasure univ - l ≤ ν.toMeasure Uᶜ := by
    rw [← comp.limsup_eq]
    exact (limsup_le_limsup (Eventually.of_forall fun n => measure_mono (μ := (μ n).toMeasure)
      (compl_subset_compl.mpr sub))).trans
        (FiniteMeasure.limsup_measure_closed_le_of_tendsto conv op.isClosed_compl)
  rw [← compl_compl U,measure_compl op.measurableSet.compl (measure_ne_top _ _)]
  exact tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp bound)

theorem orthant_bound {μ : ℕ → FiniteMeasure LowTriple} {ν ξ : FiniteMeasure LowTriple}
    {a b : Filter ℕ} [a.NeBot] [b.NeBot] (al : a ≤ atTop) (bl : b ≤ atTop)
    (va : Tendsto μ a (𝓝 ν)) (xb : Tendsto μ b (𝓝 ξ))
    (converges : ∀ r s d : ℝ, ∃ l : ℝ, Tendsto (fun n => (μ n).toMeasure.real
      (lowOrthant r s d)) atTop (𝓝 l)) (r s d : ℝ) :
    ν.toMeasure (lowOrthant r s d) ≤ ξ.toMeasure (lowOrthant r s d) := by
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  let F := fun n => lowOrthant (r-δ n) (s-δ n) (d-δ n)
  have cut : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have mono : Antitone F := by
    intro i j ij z hz
    have le : δ j ≤ δ i := one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr ij) _)
    exact ⟨(sub_le_sub_left le r).trans hz.1,(sub_le_sub_left le s).trans hz.2.1,
      (sub_le_sub_left le d).trans hz.2.2⟩
  have eq : ⋂ n, F n = lowOrthant r s d := by
    have below (x y : ℝ) (H : ∀ n, x - δ n ≤ y) : x ≤ y := by
      simpa using le_of_tendsto (tendsto_const_nhds.sub cut) (.of_forall H)
    ext z
    rw [mem_iInter]
    exact ⟨fun h => ⟨below _ _ (fun n => (h n).1),below _ _ (fun n => (h n).2.1),
      below _ _ (fun n => (h n).2.2)⟩,fun h n => ⟨(sub_le_self _ (pos n).le).trans h.1,
        (sub_le_self _ (pos n).le).trans h.2.1,(sub_le_self _ (pos n).le).trans h.2.2⟩⟩
  have closed (n : ℕ) : IsClosed (F n) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_snd.fst.add continuous_snd.snd)).inter
        (isClosed_le continuous_const (continuous_snd.fst.sub continuous_snd.snd)))
  have lim := tendsto_measure_iInter_atTop (μ := ξ.toMeasure)
    (fun n => (closed n).measurableSet.nullMeasurableSet) mono ⟨0,measure_ne_top _ _⟩
  rw [eq] at lim
  apply ge_of_tendsto lim
  filter_upwards with n
  let U := {z : LowTriple | r-δ n < z.1 ∧ s-δ n < z.2.1 + z.2.2 ∧ d-δ n < z.2.1 - z.2.2}
  have op : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const (continuous_snd.fst.add continuous_snd.snd)).inter
      (isOpen_lt continuous_const (continuous_snd.fst.sub continuous_snd.snd)))
  have sub : lowOrthant r s d ⊆ U := fun _ h => ⟨(sub_lt_self _ (pos n)).trans_le h.1,
    (sub_lt_self _ (pos n)).trans_le h.2.1,(sub_lt_self _ (pos n)).trans_le h.2.2⟩
  obtain ⟨l,H⟩ := converges (r-δ n) (s-δ n) (d-δ n)
  have L : Tendsto (fun k => (μ k).toMeasure (F n)) atTop (𝓝 (ENNReal.ofReal l)) := by
    simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using (ENNReal.continuous_ofReal.tendsto l).comp H
  refine (measure_mono sub).trans ((finite_open_bound (F := F n) va op
    (fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩) (closed n).measurableSet (L.mono_left al)).trans ?_)
  rw [← (L.mono_left bl).limsup_eq]
  exact FiniteMeasure.limsup_measure_closed_le_of_tendsto xb (closed n)

#print axioms orthant_bound
end KiwiLean.R007.BlockFourier.MacroBridge
