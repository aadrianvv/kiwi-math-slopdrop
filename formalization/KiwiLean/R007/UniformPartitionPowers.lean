import KiwiLean.R007.ExactRankedOnePart
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Express the two normalized probability limits as asymptotic
equivalents on the literal integer size variable. The graphical
equivalent is along even sizes only. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Filter Real Asymptotics
open scoped ENNReal Topology

theorem uniform_partition_power_equivalent {l : Filter ℕ} (hl : l ≤ atTop)
    {f : ℕ → ℝ} {a c : ℝ} (cp : 0 < c)
    (H : Tendsto (fun n : ℕ => (n:ℝ)^a * f n) l (𝓝 c)) :
    f ~[l] (fun n : ℕ => c * (n:ℝ)^(-a)) := by
  have B := H.div_const c
  rw [div_self cp.ne'] at B
  apply isEquivalent_of_tendsto_one
  apply B.congr'
  filter_upwards [(eventually_gt_atTop (0:ℕ)).filter_mono hl] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Pi.div_apply,rpow_neg np.le]
  field_simp [cp.ne',(rpow_pos_of_pos np a).ne']

theorem graphical_power_even {a c : ℝ} (cp : 0 < c)
    (H : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^a * (graphicalProbability (2*n)).toReal)
      atTop (𝓝 c)) :
    (fun n : ℕ => (graphicalProbability n).toReal) ~[atTop ⊓ 𝓟 {n : ℕ | Even n}]
      (fun n : ℕ => c * (n:ℝ)^(-a)) := by
  apply uniform_partition_power_equivalent inf_le_left cp
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp H ε ep)
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  rintro ⟨m,hm⟩
  rw [show n = 2*m by omega]
  exact hN _ (by omega)

#print axioms graphical_power_even
end KiwiLean.R007
