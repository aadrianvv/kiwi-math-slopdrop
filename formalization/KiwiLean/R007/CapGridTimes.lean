import KiwiLean.P4a.WindowGrid
import Mathlib.Analysis.SpecialFunctions.Exp
/-! The three clipped grids form an admissible monitor in the full interval,
with the soft wall on either cap and zero in the middle including interfaces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Real KiwiLean.P4a
abbrev CapIndex := ℚ ⊕ (ℚ ⊕ ℚ)
def capTime (L S : ℝ) : CapIndex → ℝ := Sum.elim (grid L) (Sum.elim (fun q => L+grid S q) (fun q => L+S+grid L q))
def capThreshold (L D η : ℝ) : CapIndex → ℝ := Sum.elim (fun q => D*exp (-η*grid L q))
  (Sum.elim (fun _ => 0) (fun q => D*exp (-η*(L-grid L q))))
theorem cap_time_mem {L S : ℝ} (hL : 0≤L) (hS : 0≤S) (i : CapIndex) :capTime L S i∈Icc 0 (L+S+L) := by
  rcases i with q|q|q
  · change grid L q∈Icc 0 (L+S+L)
    obtain ⟨a,b⟩:=grid_mem hL q;exact ⟨a,by linarith⟩
  · change L+grid S q∈Icc 0 (L+S+L)
    obtain ⟨a,b⟩:=grid_mem hS q;exact ⟨by linarith,by linarith⟩
  · change L+S+grid L q∈Icc 0 (L+S+L)
    obtain ⟨a,b⟩:=grid_mem hL q;exact ⟨by linarith,by linarith⟩
theorem cap_threshold_nonneg {L D η : ℝ} (hd : 0≤D) (i : CapIndex) : 0≤capThreshold L D η i := by
  rcases i with q|q|q
  · exact mul_nonneg hd (exp_pos _).le
  · exact le_rfl
  · exact mul_nonneg hd (exp_pos _).le
#print axioms cap_time_mem
end KiwiLean.R007.Gaussian
