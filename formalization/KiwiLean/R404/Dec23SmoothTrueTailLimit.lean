import KiwiLean.R404.Dec23CriticalTailLeading
/-! Exact critical 96/91 atom normalization from the actual physical first-difference bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem point_mass_of_true_critical_tail_limit {c cV:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (V:Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  simpa only [show (1+5/91:ℝ)=96/91 by norm_num] using critical_atom_of_tail_amplitude hc disk V

#print axioms point_mass_of_true_critical_tail_limit
end KiwiLean.R404.Triangular.RecordCross
end
