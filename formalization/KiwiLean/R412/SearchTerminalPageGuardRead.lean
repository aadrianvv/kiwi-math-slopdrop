import KiwiLean.R412.SearchTerminalPageGuard
import KiwiLean.R412.SearchMetadataDeskGuard
import KiwiLean.R412.SearchMetadataExactBins

/-! Literal page guard to original mathematical guard. Only static
emitted-field readbacks and the dynamic ReportStore read receipt enter;
the guard booleans themselves are never premises. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Stretch.Cone.Run
open Routing.Diagram.Search.StaticMeter
open Routing.Diagram.Search.ForestMeter
open Adaptive
open scoped Classical
noncomputable section
variable {h n : ℕ} {V E : Type} [Fintype V] [Fintype E] {H : Diagram V E}
variable {z : SerialCell h (Fin n)} {scr : z.2.key.Script}

theorem pageGuard_reads (page : PageMeta H z scr) [DecidableEq page.I]
    (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    (desk : TestDesk z.2.key.Palette d.es.Id scr.1.val (page.head.l+1))
    (report : ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (eq : z.2.key.Points (X:=Fin n)→z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (edge : z.2.key.Cells→z.2.key.Cells→Bool×ℕ)
    {M slots m k : ℕ} {L : Type} {sizes : z.2.key.Cells→ℕ}
    (rows : List (Fin (page.head.l+4)×SplitRows (z.2.key.Points (X:=Fin n)) M))
    (root : z.2.key.Points (X:=Fin n))
    (cmp : Fin (page.head.l+4)→Fin (page.head.l+4)→Bool×ℕ)
    (tag : Fin M×z.2.key.Points (X:=Fin n)→Fin M×z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (index : Fin slots≃Slots d.xs.Id d.es.Id page.head.l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (W : Menu (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells (Fin scr.1.val×Fin (page.head.l+1)))
    (B : Tables (z.2.key.Points (X:=Fin n)) page.I L z.2.key.Cells page.head.N m sizes)
    (aux : Finset (z.2.key.Points (X:=Fin n))) (r : Report (z.2.key.Points (X:=Fin n)) z.2.key.Cells M m)
    (σ : Slots (z.2.key.Points (X:=Fin n)) z.2.key.Cells page.head.l M→Fin k)
    (read : report.Reads eq edge r)
    (ok : DeskAgrees (repeatScript (rebaseScript d.es scr) (page.head.l+1) desk.names) page.img.width desk.cells)
    (name : ∀ i,PanelForms.selector (repeatScript (rebaseScript d.es scr) (page.head.l+1) desk.names)
       (fun x=>(page.img.ordinalTag d x).1) i=FinBook.rename d.xs d.es (W.names (desk.names.equiv i)))
    (width : ∀ i,(pairWidth desk.names page.img.width i).1.read=W.width (desk.names.equiv i))
    (anchor : ∀ i,(page.img.ordinalAnchor page.keys d i).1=(FinBook.menu d.xs d.ls d.es W).label i)
    (active : ∀ i,(page.img.ordinalActive page.keys d i).1=true↔i∈(FinBook.weights d.xs d.ls B.labels).labels)
    (point : ∀ i x,(page.img.ordinalPoint page.keys d i x).1=true↔x∈(FinBook.weights d.xs d.ls B.labels).points i)
    (mass : ∀ i,page.img.density.read=(FinBook.weights d.xs d.ls B.labels).mass i)
    (forbid : ∀ e x,(page.img.ordinalForbidden d e x).1=true↔d.xs.equiv x∈r.S.forbidden (d.es.equiv e))
    (auxRead : ∀ x,(page.img.ordinalAux d x).1=true↔d.xs.equiv x∈aux)
    (bRead : page.img.bRat.read=B.b) (deltaRead : page.img.delta.read=W.Δ) (KRead : page.img.K.read=B.K)
    (extra : Fintype.card z.2.key.Nodes=W.extras)
    (gridRead : value grid.1=k)
    (drawRead : ∀ i,value (draw i).1=(Carrier.grid d.xs.equiv.symm d.es.equiv.symm σ (index i)).val) :
    let paint:=fun j i x=>(paintCell rows root cmp tag j i x).1
    let out:=pageGuard page d desk report eq edge rows root cmp tag index draw grid
    out.1.1=(W.bins B aux r page.head.l).permit page.head.l M k ∧
    out.2.1=(W.bins B aux r page.head.l).crowded paint σ := by
  dsimp only
  let w:=page.img.width
  let s:Accepted (z.2.key.Points (X:=Fin n)) z.2.key.Cells M m page.head.l k :=
    ⟨r,fun j i x=>(paintCell rows root cmp tag j i x).1,σ⟩
  let A:=Carrier.accepted d.xs.equiv.symm d.es.equiv.symm s
  let Q:=FinBook.exactBins d.xs d.es desk.names W B aux r page.head.l
  let rat:=fun f:Fraction=>normalizedRead (f,f.width+3)
  have Dread:=report.ordinalDist_reads d.xs d.es w eq edge r read
  have Sread:=report.ordinalSignal_reads d.xs d.es w eq edge r read
  have hs : A.report.S=⟨fun e x=>(report.ordinalScore d.xs d.es w eq edge e x).1.read,
      fun e=>(report.ordinalLength d.es w edge e).1.read,A.report.S.forbidden,report.ordinalAmp.1.read,report.ordinalLong.1.read⟩:=by
    have sc : (fun e x=>(report.ordinalScore d.xs d.es w eq edge e x).1.read)=A.report.S.score :=
      funext fun e=>funext (Sread.1 e)
    have le : (fun e=>(report.ordinalLength d.es w edge e).1.read)=A.report.S.length :=
      funext Sread.2.1
    have am : report.ordinalAmp.1.read=A.report.S.amp:=Sread.2.2.1
    have lo : report.ordinalLong.1.read=A.report.S.longer:=Sread.2.2.2
    rw [sc,le,am,lo]
  have hd : A.report.d=fun x y=>(report.ordinalDist d.xs w eq x y).1.read:=funext fun x=>funext fun y=>(Dread x y).2.symm
  have hn : Q.names=PanelForms.selector (repeatScript (rebaseScript d.es scr) (page.head.l+1) desk.names)
        (fun x=>(page.img.ordinalTag d x).1) := by
    funext i;exact (name i).symm
  have hw (i:desk.names.Id): (normalizedRead (pairWidth desk.names w i)).1.read=Q.width i :=
    (normalizedRead_spec _).2.trans (width i)
  have hm (i:d.ls.Id): (normalizedRead ((page.img.density,page.img.density.width+3))).1.read=(FinBook.weights d.xs d.ls B.labels).mass i :=
    (normalizedRead_spec _).2.trans (mass i)
  have C:=FinBook.exactBins_constants d.xs d.es desk.names W B aux r page.head.l
  have CQ : Q.C=100*(rat page.img.bRat).1.read^2*(1+ampScale (rat page.img.delta).1.read M):=by
    rw [C.1,(normalizedRead_spec _).2,(normalizedRead_spec _).2,bRead,deltaRead]
  have BQ : Q.B=density M page.head.N d.es.data.length (rat page.img.bRat).1.read (rat page.img.delta).1.read*(rat page.img.K).1.read:=by
    rw [C.2.1,(normalizedRead_spec _).2,(normalizedRead_spec _).2,(normalizedRead_spec _).2,bRead,deltaRead,KRead]
  have LQ : Q.limit=limit M page.head.N d.es.data.length page.head.l desk.names.data.length d.xs.data.length
        (Fintype.card z.2.key.Nodes) (rat page.img.bRat).1.read (rat page.img.delta).1.read (rat page.img.K).1.read:=by
    rw [C.2.2,(normalizedRead_spec _).2,(normalizedRead_spec _).2,(normalizedRead_spec _).2,bRead,deltaRead,KRead]
    exact congrArg (fun c : ℕ=>limit M page.head.N d.es.data.length page.head.l desk.names.data.length d.xs.data.length c B.b W.Δ B.K) extra.symm
  have H:=deskGuard_bins_exact (repeatScript (rebaseScript d.es scr) (page.head.l+1) desk.names) w desk.cells ok (page.img.ordinalTag d)
    (report.ordinalLength d.es w edge) (report.ordinalScore d.xs d.es w eq edge) report.ordinalAmp report.ordinalLong
    (report.ordinalDist d.xs w eq) (fun i=>normalizedRead (pairWidth desk.names w i))
    (page.img.ordinalPoint page.keys d) (page.img.ordinalActive page.keys d) (page.img.ordinalAnchor page.keys d)
    (fun _=>normalizedRead ((page.img.density,page.img.density.width+3))) (rat page.img.bRat) (rat page.img.delta) (rat page.img.K)
    (Fintype.card z.2.key.Nodes) (ordinalPaint d.xs w rows root cmp tag) (page.img.ordinalForbidden d) (page.img.ordinalAux d)
    index draw grid A (FinBook.weights d.xs d.ls B.labels) (FinBook.menu d.xs d.ls d.es W).label Q rfl rfl
    (FinBook.exactBins_weight d.xs d.ls d.es desk.names W B aux r page.head.l)
    (normalizedRead_spec _).1 (fun x y=>(Dread x y).1) (fun _=>(normalizedRead_spec _).1) (fun _=>(normalizedRead_spec _).1)
    (ordinalPaint_value d.xs w rows root cmp tag)
    (fun e x=>(forbid e x).trans (by change _↔x∈(r.S.forbidden (d.es.equiv e)).map d.xs.equiv.symm.toEmbedding; simp))
    (fun x=>(auxRead x).trans (by change _↔x∈aux.map d.xs.equiv.symm.toEmbedding;simp))
    gridRead drawRead hs hd hn hw hm active point anchor CQ BQ LQ (normalizedRead_spec _).1
  change (pageGuard page d desk report eq edge rows root cmp tag index draw grid).1.1=_ ∧ _
  refine ⟨H.1.trans ?_,H.2.trans ?_⟩
  · exact (Carrier.tests_permit desk.names.equiv.symm (Carrier.bins d.xs.equiv.symm d.es.equiv.symm (W.bins B aux r page.head.l))
        page.head.l M k).trans (Carrier.bins_permit d.xs.equiv.symm d.es.equiv.symm (W.bins B aux r page.head.l) page.head.l M k)
  · change Q.crowded (Carrier.paint d.xs.equiv.symm s.colors) (Carrier.grid d.xs.equiv.symm d.es.equiv.symm σ)=_
    exact (Carrier.tests_crowded desk.names.equiv.symm (Carrier.bins d.xs.equiv.symm d.es.equiv.symm (W.bins B aux r page.head.l))
        (Carrier.paint d.xs.equiv.symm s.colors) (Carrier.grid d.xs.equiv.symm d.es.equiv.symm σ)).trans
      (Carrier.bins_crowded d.xs.equiv.symm d.es.equiv.symm (W.bins B aux r page.head.l) s.colors σ)

#print axioms pageGuard_reads
end
end KiwiLean.R412.BitWork
