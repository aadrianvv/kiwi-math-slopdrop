import KiwiLean.AuditC3LowTreeTrial
import Mathlib.Tactic.IntervalCases

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem root_2_0 : lowPrefixCheck 2 0 2 [] 2 = true := by decide +kernel
private theorem root_2_1 : lowPrefixCheck 2 1 1 [] 2 = true := by decide +kernel
private theorem root2 (l : ℕ) (hl : l < 2) : lowPrefixCheck 2 l (2-l) [] 2 = true := by
  interval_cases l
  · exact root_2_0
  · exact root_2_1

private theorem root_3_0 : lowPrefixCheck 3 0 3 [] 2 = true := by decide +kernel
private theorem root_3_1 : lowPrefixCheck 3 1 2 [] 2 = true := by decide +kernel
private theorem root_3_2 : lowPrefixCheck 3 2 1 [] 2 = true := by decide +kernel
private theorem root3 (l : ℕ) (hl : l < 3) : lowPrefixCheck 3 l (3-l) [] 2 = true := by
  interval_cases l
  · exact root_3_0
  · exact root_3_1
  · exact root_3_2

private theorem root_4_0 : lowPrefixCheck 4 0 4 [] 2 = true := by decide +kernel
private theorem root_4_1 : lowPrefixCheck 4 1 3 [] 2 = true := by decide +kernel
private theorem root_4_2 : lowPrefixCheck 4 2 2 [] 2 = true := by decide +kernel
private theorem root_4_3 : lowPrefixCheck 4 3 1 [] 2 = true := by decide +kernel
private theorem root4 (l : ℕ) (hl : l < 4) : lowPrefixCheck 4 l (4-l) [] 2 = true := by
  interval_cases l
  · exact root_4_0
  · exact root_4_1
  · exact root_4_2
  · exact root_4_3

private theorem root_5_0 : lowPrefixCheck 5 0 5 [] 2 = true := by decide +kernel
private theorem root_5_1 : lowPrefixCheck 5 1 4 [] 2 = true := by decide +kernel
private theorem root_5_2 : lowPrefixCheck 5 2 3 [] 2 = true := by decide +kernel
private theorem root_5_3 : lowPrefixCheck 5 3 2 [] 2 = true := by decide +kernel
private theorem root_5_4 : lowPrefixCheck 5 4 1 [] 2 = true := by decide +kernel
private theorem root5 (l : ℕ) (hl : l < 5) : lowPrefixCheck 5 l (5-l) [] 2 = true := by
  interval_cases l
  · exact root_5_0
  · exact root_5_1
  · exact root_5_2
  · exact root_5_3
  · exact root_5_4

private theorem root_6_0 : lowPrefixCheck 6 0 6 [] 2 = true := by decide +kernel
private theorem root_6_1 : lowPrefixCheck 6 1 5 [] 2 = true := by decide +kernel
private theorem root_6_2 : lowPrefixCheck 6 2 4 [] 2 = true := by decide +kernel
private theorem root_6_3 : lowPrefixCheck 6 3 3 [] 2 = true := by decide +kernel
private theorem root_6_4 : lowPrefixCheck 6 4 2 [] 2 = true := by decide +kernel
private theorem root_6_5 : lowPrefixCheck 6 5 1 [] 2 = true := by decide +kernel
private theorem root6 (l : ℕ) (hl : l < 6) : lowPrefixCheck 6 l (6-l) [] 2 = true := by
  interval_cases l
  · exact root_6_0
  · exact root_6_1
  · exact root_6_2
  · exact root_6_3
  · exact root_6_4
  · exact root_6_5

private theorem root_7_0 : lowPrefixCheck 7 0 7 [] 2 = true := by decide +kernel
private theorem root_7_1 : lowPrefixCheck 7 1 6 [] 2 = true := by decide +kernel
private theorem root_7_2 : lowPrefixCheck 7 2 5 [] 2 = true := by decide +kernel
private theorem root_7_3 : lowPrefixCheck 7 3 4 [] 2 = true := by decide +kernel
private theorem root_7_4 : lowPrefixCheck 7 4 3 [] 2 = true := by decide +kernel
private theorem root_7_5 : lowPrefixCheck 7 5 2 [] 2 = true := by decide +kernel
private theorem root_7_6 : lowPrefixCheck 7 6 1 [] 2 = true := by decide +kernel
private theorem root7 (l : ℕ) (hl : l < 7) : lowPrefixCheck 7 l (7-l) [] 2 = true := by
  interval_cases l
  · exact root_7_0
  · exact root_7_1
  · exact root_7_2
  · exact root_7_3
  · exact root_7_4
  · exact root_7_5
  · exact root_7_6

private theorem root_8_0 : lowPrefixCheck 8 0 8 [] 2 = true := by decide +kernel
private theorem root_8_1 : lowPrefixCheck 8 1 7 [] 2 = true := by decide +kernel
private theorem root_8_2 : lowPrefixCheck 8 2 6 [] 2 = true := by decide +kernel
private theorem root_8_3 : lowPrefixCheck 8 3 5 [] 2 = true := by decide +kernel
private theorem root_8_4 : lowPrefixCheck 8 4 4 [] 2 = true := by decide +kernel
private theorem root_8_5 : lowPrefixCheck 8 5 3 [] 2 = true := by decide +kernel
private theorem root_8_6 : lowPrefixCheck 8 6 2 [] 2 = true := by decide +kernel
private theorem root_8_7 : lowPrefixCheck 8 7 1 [] 2 = true := by decide +kernel
private theorem root8 (l : ℕ) (hl : l < 8) : lowPrefixCheck 8 l (8-l) [] 2 = true := by
  interval_cases l
  · exact root_8_0
  · exact root_8_1
  · exact root_8_2
  · exact root_8_3
  · exact root_8_4
  · exact root_8_5
  · exact root_8_6
  · exact root_8_7
theorem auditedLowRoots (d l : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 8) (hl : l < d) :
    lowPrefixCheck d l (d-l) [] 2 = true := by
  interval_cases d
  · exact root2 l hl
  · exact root3 l hl
  · exact root4 l hl
  · exact root5 l hl
  · exact root6 l hl
  · exact root7 l hl
  · exact root8 l hl

attribute [local irreducible] lowPrefixCheck lowCostFast exactGroupFast

theorem checkedLowCertificate : LowProfileCertificate concreteTable := by
  intro d l types hd hd' hl hlen hs hv
  have hh (c : ℕ) (hc : c ∈ types) : LowCode c ∧ 2 ≤ c := by
    have he := hv c hc
    exact ⟨he, by unfold LowCode at he; omega⟩
  have hcost : lowCostFast d = lowCost concreteTable d := funext (lowCostFast_spec d)
  simpa only [List.nil_append, exactGroupFast_spec, hcost] using
    lowPrefixCheck_sound d l (d-l) [] 2 (auditedLowRoots d l hd hd' hl) types hlen hh hs

#print axioms checkedLowCertificate
end KiwiLean.AuditC3
