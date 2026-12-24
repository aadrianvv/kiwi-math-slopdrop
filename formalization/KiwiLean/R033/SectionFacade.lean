import KiwiLean.R033.SectionInput
import KiwiLean.R033.MultipleBlockSection
/-! Verification receipt for the common generically typed physical interface. -/
namespace KiwiLean.R033
open Real
theorem light_section_rates {η:ℝ} (h:0<η) : ∃K A:ℝ,0≤K ∧ 0<A ∧ FamilySectionInput η K A :=
  conditional_kac_block_family h
theorem light_single_rates {η:ℝ} (h:0<η) : ∃K A:ℝ,0≤K ∧ 0<A ∧ SingleSectionInput η K A :=
  conditional_kac_block_section h
#print axioms light_section_rates
end KiwiLean.R033
