import KiwiLean.S0047.Prefix64ClassTable
import KiwiLean.S0047.PartitionCount64
import KiwiLean.S0047.StagedCentralizer
namespace KiwiLean.S0047
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
def staged64Energy (p : Bool) : ℤ := if p then 507657864332503381229470186079894706221271751449939322578730084861055104965162894472593882491181185420100509331783821344535689511844258731594388567021963819488378880000000 else 507657864332503381229470186079894706221271186575649982746546459552443564080414190809201817637539300394956256120073349433852310331069042979695076988037727327753338880000000
def staged64Floor (p : Bool) : ℤ := if p then 557768411679613525149059856957688523729710 else 557768411679613525149059856957688523698997

theorem staged64_cap : stagedCap 64 8 10 = 2056817343292640700006346337305775747452012010334808755488686080000000000000 := by decide

theorem staged64_energy (p : Bool) : stagedEnergy 64 8 10 p prefix64Value = staged64Energy p := by
  rw [stagedEnergy,twistCap_64,staged64_cap]
  cases p <;> decide

theorem staged64_constants (p : Bool) :
    0 ≤ staged64Energy p ∧ 0 < twiceSignedRow p prefix64Value 0 ∧ 0 < staged64Floor p ∧
    (staged64Energy p - (twiceSignedRow p prefix64Value 0)^2) * (Nat.factorial 64:ℤ) <
      staged64Energy p * (staged64Floor p)^2 := by cases p <;> decide
#print axioms staged64_energy
end KiwiLean.S0047
