import KiwiLean.R412.SearchStaticImagePort
import KiwiLean.R412.SearchStaticSourceProvenance
import KiwiLean.R412.SearchMetadataPageNumeric
import KiwiLean.R412.SearchStaticSolverInput
import KiwiLean.R412.SearchStaticSweepCounts
/-! Bind the *integer arguments* of the dynamic ordinal solver to the
concrete bare graph-input tape. The solver receives the length of the
already printed column list, the numbered bit header, and the raw lines;
the underlying mathematical Code witnesses correctness only. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
attribute [local irreducible] Shape.PreparedRow.toCode Code.rationalRows program
private def HeaderAgrees (n:ℕ) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (s:z.2.key.Script) (v:PageMeta H z s) : Prop :=
  ∃C:Code (Fin n) H, program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange ⟨serialMean o z,s⟩=some C ∧
    v.img.col.length=C.m ∧ v.head.bits=C.bits
theorem bareCode_solver_dimensions (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected) (p:FieldPage (JointField H h) n)
    (hp:p∈(bareCode H h n bits L len hn con).1) (imageV:PageMeta H p.1.1 p.1.2.1) (raw:List RawLine)
    (hv:p.2=some (imageV,raw)) :
    let o:=firstVertex n hn
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C ∧
      imageV.img.col.length=C.m ∧ imageV.head.bits=C.bits ∧ wordsRead raw=C.rationalRows := by
  intro o
  have K:=bareImage_projection (h:=h) H (HeaderAgrees (h:=h) (H:=H)) (by
    intro a s host W
    obtain ⟨pl,placed⟩:=host.1
    let : Nonempty a.z.2.key.Cells:=host.2
    let i:Input h (Fin a.n):=⟨serialMean a.o a.z,s⟩
    have N:=a.put_numeric H s host a.d rfl pl placed
    have V:=a.w.chart_counts pl s a.o List.mem_finRange
    exact ⟨a.w.toCode pl s a.o List.mem_finRange,
      accepted_program_at (h:=h) (n:=a.n) (H:=H) (edgeVal (rowEdge a.rows)) a.o i pl placed (has:=‹Nonempty a.z.2.key.Cells›) a.w W,N.1.trans V.2.2,N.2⟩) n bits L len hn con p hp (imageV,raw) hv
  obtain ⟨C,V,m,b⟩:=K
  have actual:program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C:=by
    rw [←tapeCells_eq n bits];exact V
  obtain ⟨D,Y,table⟩:=bareCode_lp_input bits L len hn con p hp imageV raw hv
  have same:D=C:=Option.some.inj (Y.symm.trans actual)
  exact ⟨C,actual,m,b,same ▸ table⟩
#print axioms bareCode_solver_dimensions
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

