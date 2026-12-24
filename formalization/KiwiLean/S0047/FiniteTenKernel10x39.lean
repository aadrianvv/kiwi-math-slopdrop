import KiwiLean.S0047.FiniteTenKernel10Last0
import KiwiLean.S0047.FiniteTenKernel10Last1
import KiwiLean.S0047.FiniteTenKernel10Last2
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x39 : List (List ℕ) := [[8,2],[9,1],[10]]
theorem tenKernel10x39_mn : tenKernel10x39.all (tenCheckRow 10) = true := by
  simp only [tenKernel10x39,List.all_cons,List.all_nil,lastTenRow0_mn,lastTenRow1_mn,lastTenRow2_mn,Bool.and_true]
theorem tenKernel10x39_sectors : tenKernel10x39.all tenSectorCheck = true := by
  simp only [tenKernel10x39,List.all_cons,List.all_nil,lastTenRow0_sectors,lastTenRow1_sectors,lastTenRow2_sectors,Bool.and_true]
end KiwiLean.S0047
