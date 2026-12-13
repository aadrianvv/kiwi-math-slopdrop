import KiwiLean.P4b.FBMRaw
import KiwiLean.P4b.FBMContinuous
import KiwiLean.P4b.FBMLamperti

/-! Unconditional existence of continuous fractional Brownian motion
and its normalized integrated Lamperti law at every Hurst index. -/
namespace KiwiLean.P4b
open Set
noncomputable section

theorem exists_fbm (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) : Nonempty (FBM.{0} h) := by
  obtain ⟨Ω,m,P,hP,X,hm,hg,hz,hk,hv⟩ := FBM.raw_exists hh.1 hh.2
  obtain ⟨B,hB,hc,he⟩ := fbm_continuous hh.1 hm hg hz hv
  exact FBM.of_version hg hz hk hB hc he

theorem exists_lamperti (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) : Nonempty (LampertiLaw.{0} h) := by
  obtain ⟨F⟩ := exists_fbm h hh
  exact ⟨F.toLamperti hh.1⟩

#print axioms exists_fbm
#print axioms exists_lamperti
end
end KiwiLean.P4b
