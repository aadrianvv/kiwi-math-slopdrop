import KiwiLean.R412.SearchTapePriceCaseBudgetGrowth
import KiwiLean.R412.SearchTapeExpectedPacket
import KiwiLean.R412.SearchTapeGraphRounds
import KiwiLean.R412.SearchTapeCoinAlign
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive PrivateGrid Stretch.Cone.Run
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
def PresentPageBill (H:Diagram V E) (h J:ℕ):Prop :=
  ∀ (a:PriceCase h (fixedNamePower h))(p:Placement H a.z.2.key)(s:a.z.2.key.Script)
    [Nonempty a.z.2.key.Cells] (_:placementBook H a.z.2.key=some p)(words:Word),
    words.length=a.n^2 → flatAdj words=edgeVal (rowEdge a.rows) →
    ∀ b:CoinField (a.w.toCode p s a.o List.mem_finRange).words,
      let q:=a.expectedPage H s p
      (q.tryPositive a.charge.1 (List.ofFn b) (q.storedSubmit words)).2 ≤ a.positiveCap ((a.n+2)^J)

def feeQuery (c:ℕ) (H:Diagram V E) (n:ℕ) (rows:Cells n) (_origin:Fin n)
    (g:SerialCell h (Fin n)) (s:g.2.key.Script) (out:PageMeta H g s×List RawLine):Prop :=
  ∀(word:Word),word.length=n^2 → flatAdj word=edgeVal (rowEdge rows) →
    ∀v:CoinField out.1.regs.fairBits,
      (out.1.tryPositive out.2 (List.ofFn v) (out.1.storedSubmit word)).2≤(n+2)^c

theorem feeQuery_transfer (c:ℕ) (H:Diagram V E) (rows:Cells n) (o:Fin n)
    (g:SerialCell h (Fin n))(s:g.2.key.Script)(stored orig:PageMeta H g s)(raw:List RawLine)(f cap:ℕ)
    (copy:stored=orig)(wid:orig.regs.fairBits=f)
    (paid:∀(w:Word),w.length=n^2 → flatAdj w=edgeVal (rowEdge rows) → ∀b:CoinField f,
      (orig.tryPositive raw (List.ofFn b) (orig.storedSubmit w)).2≤cap)(limit:cap≤(n+2)^c):
    feeQuery c H n rows o g s (stored,raw):=by
  subst stored
  intro w nw graph b
  have P:=paid w nw graph (alignCoins wid b)
  rw [alignBits] at P
  exact P.trans limit
#print axioms feeQuery_transfer
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
