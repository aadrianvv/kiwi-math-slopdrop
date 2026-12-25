import KiwiLean.R033.SechBrownianQuarter
import KiwiLean.R033.PhysicalHolders
noncomputable section
namespace KiwiLean.R033
open Set Real KiwiLean.P4b
theorem sech_all_moment_gaps (L:PathLaw stationary){γ:ℝ}(hg:3<γ):
    ∃b p r:ℝ,HasRate L.samples L.μ b ∧ b∈Icc (1/8:ℝ) (1/4) ∧
        1<p ∧ p<(γ-1)/2 ∧ 0<r ∧ r<1 ∧ 6*(b+1/48)<2*r ∧ 1<r*(γ-2*p):=by
  obtain ⟨b,hb,rate⟩:=sech_rate_bracket L
  obtain ⟨p,r,J⟩:=physical_holder_choice hg hb.2
  exact ⟨b,p,r,rate,hb,J⟩
#print axioms sech_all_moment_gaps
end KiwiLean.R033
