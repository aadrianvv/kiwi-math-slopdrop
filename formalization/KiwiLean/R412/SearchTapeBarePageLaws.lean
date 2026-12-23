import KiwiLean.R412.SearchTapeExpectedLottery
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

theorem bare_page_claims (all:AllReceipts H h) (bits:Word) (L:SourceLaws n bits) (len:bits.length=n^2)
    (hn:2≤n)(con:(sourceGraph n bits L).Connected)(v:ActualPage H h n)
    (present:v∈(bareCode H h n bits L len hn con).1)(m:PageMeta H v.1.1 v.1.2.1)(raw:List RawLine)
    (yes:v.2=some (m,raw)):
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) (firstVertex n hn) (List.finRange n) List.mem_finRange
      (inputOf (firstVertex n hn) v.1)=some C ∧ PageClaims bits m raw C:=by
  classical
  let condition:=fun (d:ℕ)(rows:Cells d)(o:Fin d)(g:SerialCell h (Fin d))(sc:g.2.key.Script)
    (t:PageMeta H g sc×List RawLine)=>∀w:Word,flatAdj w=edgeVal (rowEdge rows)→
    ∃C:Code (Fin d) H,program (H₀:=H) (flatAdj w) o (List.finRange d) List.mem_finRange (inputOf o ⟨g,sc,0⟩)=some C ∧ PageClaims w t.1 t.2 C
  have K:=bareCode_payload_contract (h:=h) H condition (n:=n)
  have link:∀(a:PriceCase h (fixedNamePower h))(sc:a.z.2.key.Script)(host:HostPass H a.z.2.key),
      a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w→
      condition a.n a.rows a.o a.z sc ((a.put H sc host a.d rfl).1,a.charge.1):=by
    intro a sc host prepared word asGraph
    let inst:=host.2
    letI : Nonempty a.z.2.key.Cells:=inst
    obtain ⟨p,hp⟩:=host.1
    let C:=a.w.toCode p sc a.o List.mem_finRange
    let P:=a.expectedPage H sc p
    have pr:program (H₀:=H) (flatAdj word) a.o (List.finRange a.n) List.mem_finRange (inputOf a.o ⟨a.z,sc,0⟩)=some C:=by
      rw [asGraph];change program (H₀:=H) _ _ _ _ ⟨serialMean a.o a.z,sc⟩=some C
      simp only [program,hp,dite_eq_left inst,prepared] <;>rfl
    refine ⟨C,pr,?_⟩
    rw [a.put_page_eq H sc host a.d rfl p hp]
    let run:=fun b:CoinField P.regs.fairBits=>(P.tryPositive a.charge.1 (List.ofFn b) (P.storedSubmit word)).1
    let e:=a.paidLottery p sc hp
    let ix:=a.resultVertices p sc
    let ie:=a.resultPieces p
    have eq:∀q,offerView a.n (run q)=CodeView C ix ie (flatAdj word) (e q):=
      a.pointwise_winner p sc hp word (all a p sc hp word asGraph)
    exact ⟨page_retry_law C ix ie (flatAdj word) e run eq,
      fun G rep con=>page_valid_law C ix ie (flatAdj word) e run eq rep con,
      fun _ ok=>page_win_law C ix ie (flatAdj word) e run eq ok⟩
  have r:=K link bits L len hn con v present (m,raw) yes
  exact r bits (tapeCells_eq n bits).symm
#print axioms bare_page_claims
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
