import KiwiLean.R412.SearchStaticImagePort
import KiwiLean.R412.SearchStaticPhysicalCapacity
import KiwiLean.R412.SearchStaticRegisterQuotes
import KiwiLean.R412.SearchStaticSweepInputs
import KiwiLean.R412.SearchStaticClockExtraction
import KiwiLean.R412.SearchStaticMeasuredSolver
/-! Final clock-register handoff from the actual bare-graph stream.
The LP columns, cut allowance, attempts, paint trials, bit header,
offset alphabet and *entire* uniform bit supply all belong to the same
original Code. Neither a feasible tableau nor a winning page is input. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
private def SourceFits (n:ℕ) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (s:z.2.key.Script)
    (v:PageMeta H z s):Prop:=
  ∃C:Code (Fin n) H,program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange ⟨serialMean o z,s⟩=some C ∧
    (sourceScan v).1=formalSweep C
theorem bareCode_sweep_source (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected) (p:FieldPage (JointField H h) n) (hp:p∈(bareCode H h n bits L len hn con).1)
    (imageV:PageMeta H p.1.1 p.1.2.1) (raw:List RawLine) (hv:p.2=some (imageV,raw)) :
    let o:=firstVertex n hn
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C ∧
      (sourceScan imageV).1=formalSweep C ∧ wordsRead raw=C.rationalRows := by
  intro o
  have K:=bareImage_projection (h:=h) H (SourceFits (h:=h) (H:=H)) (by
    intro a s host W
    obtain ⟨pl,placed⟩:=host.1
    let : Nonempty a.z.2.key.Cells:=host.2
    let i:Input h (Fin a.n):=⟨serialMean a.o a.z,s⟩
    exact ⟨a.w.toCode pl s a.o List.mem_finRange,
      accepted_program_at (h:=h) (n:=a.n) (H:=H) (edgeVal (rowEdge a.rows)) a.o i pl placed (has:=‹Nonempty a.z.2.key.Cells›) a.w W,
      (a.put_sweep_source s host a.d rfl pl placed).trans (a.sweep_code pl s)⟩) n bits L len hn con p hp (imageV,raw) hv
  obtain ⟨C,V,F⟩:=K
  have orig:program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C:=by
    rw [←tapeCells_eq n bits];exact V
  obtain ⟨D,Y,table⟩:=bareCode_lp_input bits L len hn con p hp imageV raw hv
  have same:D=C:=Option.some.inj (Y.symm.trans orig)
  exact ⟨C,orig,F,same ▸ table⟩
theorem bareCode_coin_registers (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected) (p:FieldPage (JointField H h) n) (hp:p∈(bareCode H h n bits L len hn con).1)
    (imageV:PageMeta H p.1.1 p.1.2.1) (raw:List RawLine) (hv:p.2=some (imageV,raw)) :
    let o:=firstVertex n hn
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C ∧
      CoinReads C (readSupplyRegisters imageV).1 ∧ wordsRead raw=C.rationalRows := by
  obtain ⟨C,R,F,table⟩:=bareCode_sweep_source bits L len hn con p hp imageV raw hv
  exact ⟨C,R,clockSourceReads C imageV F,table⟩
#print axioms bareCode_coin_capacity
#print axioms bareCode_coin_registers
#print axioms bareCode_coin_register_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

