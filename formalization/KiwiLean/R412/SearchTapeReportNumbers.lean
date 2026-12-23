import KiwiLean.R412.SearchTapeSignalBankCost
import KiwiLean.R412.SearchTapeAbsGap
import KiwiLean.R412.SearchMetadataBoardHotFees
/-! Numerical report bank charges, independent of the stored geometric clock. -/
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.BoardMeter
def dirCap (raw D part:QueryCap) (right:ℕ):QueryCap:=
  let rad:=QueryCap.toll right (ReportPrice.rad raw raw D)
  (⟨3*rad.width+2,absGapFee rad.width rad.fee⟩:QueryCap).join part

def jointCap (N key shelf price:ℕ) (d b old:QueryCap):QueryCap:=
  let w:=d.width+b.width+old.width;let c:=d.fee+b.fee+old.fee
  ⟨boardWidth shelf w,emitDirectionFee N key+jointBill (N+2) shelf price w c+3⟩

def metricWriteFee (n:ℕ) (j:QueryCap):=(1+n^2*(j.fee+invBill j.width+8))+3*(n+1)^2+3
def postBill (n d N M l:ℕ) (joint raw denom delta part b:QueryCap) (right eq:ℕ):=
  metricWriteFee n joint+ReportPrice.reportFee d n l M (ReportPrice.score N M raw denom delta part right) b right eq+4

end KiwiLean.R412.BitWork
