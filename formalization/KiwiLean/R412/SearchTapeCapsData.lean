import KiwiLean.R412.SearchTapeFacePower
/-! Numerical uniform tier used by every charged strip. -/
namespace KiwiLean.R412.BitWork
def allStripCap (u rank:ℕ):QueryCap:=
  ⟨u+cellWidth (u+u),u+3*rank+5+(u+u+cellFee (u+u)+4)+6*rank+7⟩
noncomputable def stripExponent := Classical.choose FeeBounds.uniform_part_cap

end KiwiLean.R412.BitWork
