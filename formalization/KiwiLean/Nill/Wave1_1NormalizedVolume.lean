import KiwiLean.Nill.Wave1_1ActualWidthCount
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace Topology
namespace KiwiLean.Wave1_1

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem relativeLatticeVolume_pos [Finite I] [Finite J] [Nonempty J]
    (A : Module.Basis I ℝ E) (v : J → E)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    0 < relativeLatticeVolume A (convexHull ℝ (range v)) := by
  let P := convexHull ℝ (range v)
  have hnon : (↑(affineSpan ℝ P) : Set E).Nonempty :=
    (range_nonempty v).mono ((subset_convexHull ℝ _).trans (subset_affineSpan ℝ _))
  have hs : affineSpan ℝ P = ⊤ := by
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty hnon).mp
    rw [direction_affineSpan]
    exact hspan
  have hI := ((convex_convexHull ℝ (range v)).interior_nonempty_iff_affineSpan_eq_top).mpr hs
  have hVol := Measure.measure_pos_of_nonempty_interior (volume : Measure E) hI
  have hfinite := ((finite_range v).isCompact_convexHull ℝ).measure_ne_top (μ := volume)
  have hCov : 0 < volume (ZSpan.fundamentalDomain A) :=
    bot_lt_iff_ne_bot.mpr (ZSpan.measure_fundamentalDomain_ne_zero A)
  have hCovfin := (Bornology.IsBounded.measure_lt_top (μ := volume) (ZSpan.fundamentalDomain_isBounded A)).ne
  exact div_pos (ENNReal.toReal_pos hVol.ne' hfinite) (ENNReal.toReal_pos hCov.ne' hCovfin)

theorem lattice_count_scaled_converges_to_volume
    [Fintype I] [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [Fintype J] [Nonempty J] (b : OrthonormalBasis I ℝ E) (A : Module.Basis I ℝ E) (v : J → E)
    (hA : ∀ i, v i ∈ Submodule.span ℤ (range A))
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    Tendsto (fun n : ℕ => (latticePointCount A ((n:ℝ) • convexHull ℝ (range v)) : ℝ) /
      (n:ℝ)^(Module.finrank ℝ E)) atTop (𝓝 (relativeLatticeVolume A (convexHull ℝ (range v)))) := by
  let P := convexHull ℝ (range v)
  let V := relativeLatticeVolume A P
  let d := Module.finrank ℝ E
  let C := polytopeCountConstant (Fintype.card I) d
  have hV : 0 < V := relativeLatticeVolume_pos A v hspan
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (max C (((2:ℝ)^d*C*V)/ε)))
  refine ⟨m,fun n hn => ?_⟩
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) < n := ((le_max_left _ _).trans_lt hm).trans_le hmn
  have hn' : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
  have hbig : C < (n:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hm.trans_le hmn)
  have H := actual_width_count_dilate b A v hspan (w := 1) (by norm_num)
    (integral_full_hull_has_unit_width A v hA hspan) n hn'
    (by simpa only [mul_one] using hbig.le)
  simp only [mul_one] at H
  let t : ℝ := (latticePointCount A ((n:ℝ) • P) : ℝ)
  have hnD : 0 < (n:ℝ)^d := by positivity
  change |t / ((n:ℝ)^d*V) - 1| ≤ (2:ℝ)^d*(C/(n:ℝ)) at H
  have HX : t / (n:ℝ)^d - V = (t / ((n:ℝ)^d*V) - 1)*V := by
    field_simp [hnD.ne',hV.ne']
  change dist (t / (n:ℝ)^d) V < ε
  rw [Real.dist_eq,HX,abs_mul,abs_of_nonneg hV.le]
  refine (mul_le_mul_of_nonneg_right H hV.le).trans_lt ?_
  have hNum : ((2:ℝ)^d*C*V)/ε < (n:ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hm.trans_le hmn)
  have hh : ((2:ℝ)^d*C*V)/(n:ℝ) < ε := by
    apply (div_lt_iff₀ (by linarith)).mpr
    exact mul_comm (n:ℝ) ε ▸ (div_lt_iff₀ hε).mp hNum
  convert hh using 1
  ring

#print axioms relativeLatticeVolume_pos
#print axioms lattice_count_scaled_converges_to_volume
end KiwiLean.Wave1_1
