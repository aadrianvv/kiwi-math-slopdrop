import KiwiLean.R404.Dec26TileFootprintBag
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Changing individual components to their own lattice centres uniformly
on a common (possibly completely dependent) coupling preserves convergence
in probability, allowing the empty bag and infinite extended distances. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem in_measure_of_uniform_edist {X Ω:Type*} [PseudoEMetricSpace X][MeasurableSpace Ω]
    (μ:Measure Ω)(f g:ℕ→Ω→X)(G:Ω→X)(h:TendstoInMeasure μ g atTop G)
    (small:∀δ:ℝ,0<δ→∀ᶠ n in atTop,∀x,edist (f n x) (g n x)≤ENNReal.ofReal δ):
    TendstoInMeasure μ f atTop G:=by
  apply tendstoInMeasure_of_ne_top
  intro ε pos fin
  let a:=ε.toReal/3
  have ap:0<a:=div_pos (ENNReal.toReal_pos pos.ne' fin) (by norm_num)
  have short:ENNReal.ofReal a+ENNReal.ofReal a<ε:=by
    rw [←ENNReal.ofReal_add ap.le ap.le,←ENNReal.ofReal_toReal fin]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos pos.ne' fin)).mpr
      (by dsimp only [a];linarith only [ENNReal.toReal_pos pos.ne' fin])
  have law:=h (ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ap)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds law
      (Eventually.of_forall (fun _=>zero_le))
  filter_upwards [small a ap] with n near
  apply measure_mono
  intro x bad
  by_contra good
  have ne:edist (g n x) (G x)<ENNReal.ofReal a:=lt_of_not_ge good
  have D:edist (f n x) (G x)<ε:=(edist_triangle _ _ _).trans_lt
    ((add_le_add (near x) ne.le).trans_lt short)
  exact D.not_ge bad

#print axioms in_measure_of_uniform_edist
end KiwiLean.R404.GPSRoom
end
