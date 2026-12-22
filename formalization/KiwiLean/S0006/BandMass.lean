import KiwiLean.S0006.BodyVolume
import Mathlib.Analysis.SpecificLimits.Basic

namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology symmDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
  [(volume : Measure F).IsAddHaarMeasure]

theorem symm_band_mass :
    volume.real (productBody F ∩ positiveBand F) = volume.real (productBody F ∩ negativeBand F) := by
  let r : ℝ × F → ℝ × F := fun p => (-p.1,p.2)
  have hmap : MeasurePreserving r volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure F))
  have hB : MeasurableSet (productBody F ∩ positiveBand F) :=
    productBody_closed.measurableSet.inter (isClosed_Icc.preimage continuous_fst).measurableSet
  have hpre : r ⁻¹' (productBody F ∩ positiveBand F) = productBody F ∩ negativeBand F := by
    ext p
    constructor
    · rintro ⟨hp,hq⟩
      have hp' := productBody_reflection (r p) hp
      change (-(-(p.1)),p.2) ∈ productBody F at hp'
      refine ⟨by simpa using hp',?_⟩
      change (-33/40:ℝ) ≤ p.1 ∧ p.1 ≤ -27/40
      change (9/10:ℝ)*(3/4) ≤ -p.1 ∧ -p.1 ≤ (11/10:ℝ)*(3/4) at hq
      constructor <;> linarith [hq.1,hq.2]
    · rintro ⟨hp,hq⟩
      refine ⟨productBody_reflection p hp,?_⟩
      change (9/10:ℝ)*(3/4) ≤ -p.1 ∧ -p.1 ≤ (11/10:ℝ)*(3/4)
      change (-33/40:ℝ) ≤ p.1 ∧ p.1 ≤ -27/40 at hq
      constructor <;> linarith [hq.1,hq.2]
  simp only [measureReal_def]
  rw [← hpre, ← Measure.map_apply hmap.measurable hB, hmap.map_eq]

theorem peak_and_waist (hn : 250*rho^(Module.finrank ℝ F) ≤ 1/3) :
    volume.real (productBody F) / 3 ≤ volume.real (productBody F ∩ positiveBand F) ∧
      volume.real (productBody F ∩ waistBand (3/4)) ≤ volume.real (productBody F)/3 := by
  have hV : 0 ≤ (volume : Measure (ℝ × F)).real (productBody F) := measureReal_nonneg
  have hO := (outside_peak_volume_bound (F := F)).trans (mul_le_mul_of_nonneg_right hn hV)
  have hTfin : (volume : Measure (ℝ × F)) (productBody F) ≠ ⊤ := productBody_compact.measure_lt_top.ne
  have hA := measureReal_union_le (μ := (volume : Measure (ℝ × F)))
    ((productBody F ∩ positiveBand F) ∪ (productBody F ∩ negativeBand F))
    (productBody F \ (positiveBand F ∪ negativeBand F))
  have hB := measureReal_union_le (μ := (volume : Measure (ℝ × F)))
    (productBody F ∩ positiveBand F) (productBody F ∩ negativeBand F)
  have heq : ((productBody F ∩ positiveBand F) ∪ (productBody F ∩ negativeBand F)) ∪
      (productBody F \ (positiveBand F ∪ negativeBand F)) = productBody F := by
    ext p; simp; tauto
  rw [heq] at hA
  have hSym := symm_band_mass (F := F)
  constructor
  · linarith
  · have hsubset : productBody F ∩ waistBand (3/4) ⊆ productBody F \ (positiveBand F ∪ negativeBand F) := by
      intro p hp
      refine ⟨hp.1,?_⟩
      rintro (hpp | hpn)
      · change (9/10:ℝ)*(3/4) ≤ p.1 ∧ p.1 ≤ (11/10:ℝ)*(3/4) at hpp
        have hw : p.1 ≤ (3/4:ℝ)/2 := hp.2.2
        linarith [hpp.1]
      · change (-33/40:ℝ) ≤ p.1 ∧ p.1 ≤ -27/40 at hpn
        have hw : -(3/4:ℝ)/2 ≤ p.1 := hp.2.1
        linarith [hpn.2]
    have hb := measureReal_mono (μ := (volume : Measure (ℝ × F))) hsubset (measure_ne_top_of_subset sdiff_subset hTfin)
    linarith

/-- The actual product-coordinate hourglass has fixed relative distance from
all compact convex competitors once the dimension is large. -/
theorem productBody_distance (hn : 250*rho^(Module.finrank ℝ F) ≤ 1/3)
    {D : Set (ℝ × F)} (hDc : IsCompact D) (hDv : Convex ℝ D) :
    volume.real (productBody F)/10 ≤ volume.real (productBody F ∆ D) := by
  obtain ⟨hp,hw⟩ := peak_and_waist (F := F) hn
  exact distance_from_convex (productBody F) D (3/4) (by norm_num)
    productBody_compact hDc hDv productBody_reflection productBody_vol_pos hp hw

theorem eventually_high_dimension : ∃ N : ℕ, ∀ n ≥ N, 250*rho^n ≤ 1/3 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt_one).const_mul (250:ℝ)
  have h' : Tendsto (fun n : ℕ => 250*rho^n) atTop (𝓝 (0:ℝ)) := by simpa using h
  have he := h'.eventually (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  exact ⟨N,fun n hn => (hN n hn).le⟩

end KiwiLean.S0006
