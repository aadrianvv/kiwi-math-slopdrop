import KiwiLean.R404.Dec23CriticalVolumeTailLower
import KiwiLean.R404.Dec23CriticalVolumeTailUpper
/-! Genuine finite-size tail, with its sharp exponent and no prefactor-limit
assertion. The local cluster-volume atom is not an input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_finite_tail_two_sided_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃b B:ℝ,0<b ∧ 0<B ∧ ∀ᶠ n:ℕ in atTop,
      b*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)):=by
  obtain ⟨b,bp,L⟩:=critical_finite_tail_lower_from_disk hc lim
  obtain ⟨B,Bp,U⟩:=critical_finite_tail_upper_from_disk hc lim
  exact ⟨b,B,bp,Bp,L.and U⟩

#print axioms critical_finite_tail_two_sided_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
