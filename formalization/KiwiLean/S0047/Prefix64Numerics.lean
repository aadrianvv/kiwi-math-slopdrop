import KiwiLean.S0047.Prefix64ClassTable
import KiwiLean.S0047.PartitionCount64
import KiwiLean.S0047.IdentityCut
namespace KiwiLean.S0047
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
def prefix64Energy (p : Bool) : ℤ := if p then 507696907051702795389602753903665162421087802258154691184803702330034236500508214509792420200916410586644403667728301462300862928579797588564155318458763819488378880000000 else 507696907051702795389602753903665162421087237383865351352620077021422695615759510846400355347274525561500150456017829551617483747804581836664843739474527327753338880000000
def prefix64Floor (p : Bool) : ℤ := if p then 3173151975979973169086918245558052678133959 else 3173151975979973169086918245558052678128562
theorem prefix64Energy_eq (p : Bool) :
    shortSourceEnergy 64 8 p prefix64Value = prefix64Energy p := by
  rw [shortSourceEnergy,twistCap_64]
  cases p <;> decide
theorem prefix64_constants (p : Bool) :
    0 ≤ prefix64Energy p ∧ 0 < twiceSignedRow p prefix64Value 0 ∧ 0 < prefix64Floor p ∧
    (prefix64Energy p - (twiceSignedRow p prefix64Value 0)^2) * (Nat.factorial 64:ℤ) <
      prefix64Energy p * (prefix64Floor p)^2 := by cases p <;> decide
#print axioms prefix64Energy_eq
end KiwiLean.S0047
