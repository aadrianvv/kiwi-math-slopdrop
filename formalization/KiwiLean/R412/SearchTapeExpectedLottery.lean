import KiwiLean.R412.SearchTapeExpectedControl
import KiwiLean.R412.SearchStaticStoredQuality
import KiwiLean.R412.SearchStaticOriginalWords
import KiwiLean.R412.SearchStaticCodeRows
/-! Remove raw LP width, LP order and systematic dimensions at the actual
printed positive entry. The genuine tape experiment is a bijection of
its own declared number of fair bits, rather than a new independent
formal schedule for each property. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.BitWork
def alignCoins {a b:ℕ} (e:a=b):CoinField a≃CoinField b:=by subst b;exact Equiv.refl _
theorem alignBits {a b:ℕ} (e:a=b) (v:CoinField a):List.ofFn (alignCoins e v)=List.ofFn v:=by subst b;rfl
end KiwiLean.R412.BitWork
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter PrivateGrid
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
def paidLottery (placed:placementBook H a.z.2.key=some p):CoinField (P).regs.fairBits≃(C).Tape:=
  (alignCoins (a.expectedRegisters p scr placed).words).trans (a.expectedLottery p scr)
theorem pointwise_winner (placed:placementBook H a.z.2.key=some p) (bits:Word)
    (terminal:∀b:CoinField (C).words,a.TerminalReceipt p scr placed bits b) (v:CoinField (P).regs.fairBits):
    offerView a.n ((P).tryPositive a.charge.1 (List.ofFn v) ((P).storedSubmit bits)).1=
      CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits) (a.paidLottery p scr placed v):=by
  let e:=alignCoins (a.expectedRegisters p scr placed).words
  have E:linesView a.charge.1=namedView (C).problem (C).order:=a.actual_words.trans (a.w.codeWords p scr a.o List.mem_finRange).symm
  have F:=a.storedQuality.2
  have T:=a.expected_control p scr placed bits (e v) a.charge.1 E a.w.numCols (1+8*a.wireBound) (by omega)
    (fun z hz=>⟨(F z hz).1.le,(F z hz).2.1⟩) (terminal (e v))
  simpa only [e,alignBits] using T
#print axioms pointwise_winner
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
