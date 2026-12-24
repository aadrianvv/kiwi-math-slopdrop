import KiwiLean.R412.SearchTapeExpectedReceipt
import KiwiLean.R412.SearchTapeGraphRounds
import KiwiLean.R412.SearchTapeWinningCell

/-! Every nonempty slot of the graph-only static deck and *every*
binary word, including false geometric guesses. A PriceCase, placement
and original Code are recovered only in the proof. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
structure PageClaims (bits:Word) (m:PageMeta H z s) (raw:List RawLine) (C:Code (Fin n) H):Prop where
  retry: prob (fun b:CoinField m.regs.fairBits=>(m.tryPositive raw (List.ofFn b) (m.storedSubmit bits)).1=none)≤7/8
  valid: ∀ (G:SimpleGraph (Fin n)),Represents (flatAdj bits) G→G.Connected→∀(b:CoinField m.regs.fairBits)(u:DiskFrame×Fraction),
    (m.tryPositive raw (List.ofFn b) (m.storedSubmit bits)).1=some (some u)→(u.1.interpret n).Valid H G u.2.read
  good: ∀K:ℝ,C.Wins (flatAdj bits) K→∀b:CoinField m.regs.fairBits,
    (m.tryPositive raw (List.ofFn b) (m.storedSubmit bits)).1≠none→
    ∃p,(m.tryPositive raw (List.ofFn b) (m.storedSubmit bits)).1=some (some p) ∧ (p.2.read:ℝ)≤K
/-- The non-probabilistic terminal receipt is local and identical to the
terminal module, including the actual finite storage used for the paint,
dynamic report, and archived proposal. -/
def AllReceipts (H:Diagram V E) (h:ℕ):Prop:=
  ∀(a:PriceCase h (fixedNamePower h))(p:Placement H a.z.2.key)(s:a.z.2.key.Script)
    [Nonempty a.z.2.key.Cells](placed:placementBook H a.z.2.key=some p)(bits:Word),
    flatAdj bits=edgeVal (rowEdge a.rows)→∀b,a.TerminalReceipt p s placed bits b

def OriginalClaims (H:Diagram V E) (h:ℕ) : Prop :=
  ∀ (n:ℕ)(bits:Word)(L:SourceLaws n bits)(len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected)
    (v:ActualPage H h n),v∈(bareCode H h n bits L len hn con).1 →
    ∀(m:PageMeta H v.1.1 v.1.2.1)(raw:List RawLine),v.2=some (m,raw) →
      ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) (firstVertex n hn) (List.finRange n) List.mem_finRange
        (inputOf (firstVertex n hn) v.1)=some C ∧ PageClaims bits m raw C
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
