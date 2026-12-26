import KiwiLean.S0047.Middle27SlimCovered
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open Seven
set_option maxRecDepth 35000
set_option maxHeartbeats 600000
def auditedBands : List (List Hint) := [band201,band202,band301,band302,band303,band401,band402,band403,band404,band501,band502,band503,band504,band505,band603,band604,band605,band606,band704,band705,band706,band707,band805,band806,band807,band808,band906,band907,band908,band909,band1007,band1008,band1009,band1010,band1108,band1109,band1110,band1111,band1209,band1210,band1211,band1212]
def tagCount (t : ℕ) : ℕ := (auditedBands.map (fun xs => xs.countP fun h => h.1 == t)).sum

/-- All 42 nonempty-or-eligible row-width bands were verified by the original
    scan. These are counts of the original witnesses, not multiplicities. -/
theorem classified_coverage : Covered ∧ auditedBands.length = 42 ∧
    (auditedBands.map List.length).sum = 1398 ∧
    tagCount 0 = 912 ∧ tagCount 1 = 446 ∧ tagCount 2 = 39 ∧ tagCount 3 = 1 := by
  refine ⟨covered, ?_⟩
  decide +kernel

#print axioms classified_coverage
end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
