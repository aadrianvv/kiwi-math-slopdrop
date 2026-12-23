import KiwiLean.R412.SearchTapeGraphRounds
import KiwiLean.R412.SearchTapeCoinAlign
/-! Read back the candidate *at its physical array address*. The
default empty slot is a permanent reject, not a random retry; the
selected winning address need not be known to the algorithm. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (ps:List (ActualPage H h n)) (bits:Word) (i:Fin ps.length)
set_option quotPrecheck false
local notation "call" => fieldRun (deckWidth ps) (deckRun ps (physicalSubmit bits)) i
theorem empty_run (no:ps[i].2=none) (word:Word):
    (deckRun ps (physicalSubmit bits) i word).1=some none:=by
  rw [deckRun_read];simp only [printedRun,no]
omit [Fintype V] [Fintype E] in
theorem positive_width (m:PageMeta H ps[i].1.1 ps[i].1.2.1) (r:List RawLine) (yes:ps[i].2=some (m,r)):
    (deckWidth ps i).1=m.regs.fairBits:=by
  rw [deckWidth_read];simp only [printedWidth,yes]
theorem positive_draw (m:PageMeta H ps[i].1.1 ps[i].1.2.1) (r:List RawLine) (yes:ps[i].2=some (m,r))
    (v:CoinField (deckWidth ps i).1):
    (call v).1=(m.tryPositive r (List.ofFn (alignCoins (positive_width ps i m r yes) v)) (m.storedSubmit bits)).1:=by
  rw [alignBits];change (deckRun ps (physicalSubmit bits) i _).1=_
  rw [deckRun_read];simp only [printedRun,physicalSubmit,yes]

#print axioms empty_run
#print axioms positive_width
#print axioms positive_draw
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
