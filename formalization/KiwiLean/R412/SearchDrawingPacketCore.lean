import KiwiLean.R412.SearchListedCore
import KiwiLean.R412.SearchEmittedScript
import KiwiLean.R412.SearchPreparedSockets
import KiwiLean.R412.RenderedOrders
import KiwiLean.R412.SearchRawBudget
import KiwiLean.R412.GeometryIndices
import KiwiLean.R412.SearchRawSubmissionCore
import KiwiLean.R412.SearchDrawingInput

/-! The listed finite experiment: compiles mutually dependent transport and semantic layers in one environment. -/

section
-- SearchListedOperational

/-! The verified geometric experiment with the actual explicit equality decisions of the finite code (not a classical oracle for any point, socket, or host label). -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing
open Markers
namespace Scheme.Catalogue.Junctions
open Adaptive Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid Shifts.Exact Stretch.Cone.Run
variable {X J I B L E V V₀ E₀ Y F Λ Γ : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [dx : DecidableEq X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests) [Fintype V] [dv : DecidableEq V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [Fintype Y] [dy : DecidableEq Y] [Fintype F] [df : DecidableEq F] [Fintype E₀] [de : DecidableEq E₀] [Fintype Λ]
  [DecidableEq B] [DecidableEq E] {H₀ : Diagram V₀ E₀}
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) (xs : List X) (all : ∀z,z∈xs)
  [DecidableEq (R.sheet.Rows (m:=m))]
  (Z : Menu X (J×I×X) E Λ) {j : Λ ≃ C.Test} {mask : X→Bool}
  (mt : Z.SameTests (C.menu Z.raw mask) j) (hm : ∀x,mask x=true ↔ R.aux x)
  (raw : ∀e z,(Z.raw e z:ℝ)=(R.ruler e).ρ z) (hD : Z.D=R.D)
  (forb : Z.forbidden=(C.menu Z.raw mask).forbidden)
  {Tg : Type} [MetricSpace Tg] [MeasurableSpace Tg] [BorelSpace Tg]
  {f : Interpolation R.graph Tg} {T : Host Tg E} (M : R.sheet.Data f R.b) (U' : R.sheet.Transport f T)
  (x : X) (rows : List (R.sheet.Rows (m:=m))) (hr : ∀i,i∈rows)
  {v t : ℕ} (w : Supply X E R.M R.N m (levels (Fintype.card X)) (gridSize (Fintype.card X)) v t)

include raw hD forb all hr M H U' mt hm in
theorem Ports.listed_submit_with_decisions (g₀ : Adj V) (hg₀ : Represents g₀ G) (o : List E) (ho : ∀e,e∈o)
    (r : List C.Pick) (complete : ∀a,a∈r) (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (aug : Augmentation G R.graph) (hs : G.Connected)
    (edge : ∀ x y, G.Adj x y → R.graph.Adj (aug.inc x) (aug.inc y))
    (anchors : P.Anchors) (B₀ : Linkage (S.roads P H) H₀ Y F)
    (blue : Blueprint X E Γ B₀.split.Gap F) {pick : Γ ≃ C.Pick}
    (design : blue.SameDrawing (B₀.sockets.blueprint (Fintype.card V) o r) pick)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    let Q:=R.listedTables Jc xs
    let P₀:=R.sheet.matrix Jc.toEmbedding
    let b:=Tests.blockBits R.enc
    let cap:=2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)
    let out:=blue.submit Z Q P₀ rows b x R.auxiliary (B₀.split.diagram.turn B₀.flip)
      B₀.sockets.vertex g₀ (Sum.inl ∘ aug.inc) (Program.pos R x) w
    out ≠ none → ∃ z,out=some (some z) ∧ (z.2:ℝ)≤cap := by
  have hx' : dx=Classical.decEq X := Subsingleton.elim _ _
  have hv' : dv=Classical.decEq V := Subsingleton.elim _ _
  have hy' : dy=Classical.decEq Y := Subsingleton.elim _ _
  have hf' : df=Classical.decEq F := Subsingleton.elim _ _
  have he' : de=Classical.decEq E₀ := Subsingleton.elim _ _
  subst dx dv dy df de
  exact S.listed_submit_wins P H Jc xs all Z mt hm raw hD forb M U' x rows hr w
    g₀ hg₀ o ho r complete htree U K hδ g aug hs edge anchors B₀ blue design hV hu hb hd he ht hx hW

#print axioms Ports.listed_submit_with_decisions
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing

end
end

section
-- SearchEmittedDrawing

/-! No output map needs to be conjugated: the recovered linkage is on the
particular installed host and its literal fresh identifiers. The source-list
decoder and schematic blueprint differ only by a proven ordered renaming. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Bump.Exact Perturbation Perturbation.Exact Shifts.Exact Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} [Fintype X] [DecidableEq X]
  {h D : ℕ} {b : Shape h} {g : Adj X} {xs : List X} {c : b.Clues X}
  (w : b.PreparedRow g xs c D) (o : X) (hx : ∀x,x∈xs) (p : Placement H₀ b)
  {C : (w.scheme o).Catalogue} {N : C.Junctions} (Q : ∀ e,N.Road e)
  (ports : ∀e x,b.portBit e x=true ↔ N.onPort e x) (ends : ∀e,(Q e).internal=b.junctionBit (b.ruledTo e))
  (s : b.Script) (u : Fin s.1.val ≃ C.Pick) (sel : ∀i,(PanelForms.selector s w.tag i).SameDisplay (C.orderedName (u i)))
  (ord : (List.finRange _).map u=(univ : Finset C.Pick).toList)

include hx sel ord in
theorem emitted_drawing_matches (elist : List b.Cells) :
    let link:=w.installedLinkage o p Q ports ends
    let B:=link.sockets.blueprint (Fintype.card X) elist (univ : Finset C.Pick).toList
    let bank:=(rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o).source.1
    (w.renderPlan s p elist bank).SameDrawing B u := by
  intro link B bank
  refine ⟨?_,sel,ord,rfl,rfl,?_,rfl,rfl,rfl,rfl,w.render_metric s o hx p elist,rfl⟩
  · funext e x
    have test : (w.renderPlan s p elist bank).port e x=b.portBit e x:=by cases x <;> rfl
    have flag : B.port e x=true ↔ N.onPort e x := by
      let _ : DecidableEq (b.Points (X:=X)) := Classical.decEq _
      exact N.flags_iff e x
    exact test.trans (Bool.eq_iff_iff.mpr ((ports e x).trans flag.symm))
  exact funext (fun e=>(ends e).symm)

#print axioms emitted_drawing_matches
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

end
end

section
-- SearchRowAllowance

/-! No shape-specific hidden size advice is required by the geometric
constant: even an arbitrary declared row obeys the fixed-host cardinality
and logarithmic width allowances. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 100000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Markers Adaptive Perturbation Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h} {g : Adj X} {xs : List X}
  {c : b.Clues X} (w : b.PreparedRow g xs c D) (o : X)

theorem all_shape_allowance :
    let R:=w.scheme o
    let m:=count (b:=b) (X:=X)
    let k:=capacity h
    m≤Fintype.card X+k ∧ R.b≤k ∧ R.Δ≤k ∧ Fintype.card b.Cells≤k ∧
      Fintype.card b.Palette≤k ∧ R.auxiliary.card≤k ∧ R.W≤k*levels m^3 := by
  intro R m k
  have pow : h+1≤(h+1)^4:=Nat.le_self_pow (by decide : 4≠0) _
  have bound : 4*h≤directions h:=by unfold directions;omega
  have hk : 4*h≤k:=bound.trans (capacity_spec h).2.1
  have desc := b.sizes.1
  have p := b.palette_bound
  have e := b.cell_count
  refine ⟨?_,(capacity_spec h).2.1,(capacity_spec h).2.2.1,by omega,by omega,?_,allowance_le h m⟩
  · change Fintype.card (X ⊕ b.Nodes)≤Fintype.card X+k
    rw [Fintype.card_sum];omega
  rw [w.auxiliary_count o]
  omega

end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
#print axioms KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow.all_shape_allowance

end
end

section
-- SearchStockRowWins

/-! A trusted geometric chart on one good prepared row gives a genuinely
winning stock code in the common decoder itself, with no supplied
conclusion about its outputs, ordering, optimizer, grid, or price. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 440000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Markers Adaptive Bump.Exact Perturbation Perturbation.Exact Shifts.Exact Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} [Fintype X] [DecidableEq X] [Fintype E₀] [DecidableEq E₀]
  {h D : ℕ} {b : Shape h} [Nonempty b.Cells] {g : Adj X} {xs : List X} {c : b.Clues X}
  (w : b.PreparedRow g xs c D) (p : Placement H₀ b) (o : X) (hx : ∀z,z∈xs) [Nonempty (TreeId (b:=b) (X:=X))]
  {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected) (hn : 2≤count (b:=b) (X:=X))
  {C : (w.scheme o).Catalogue} {N : C.Junctions} (S : N.Ports)
  (P : (w.scheme o).Tracks) (H : (w.scheme o).LocalTests)
  (ports : ∀e z,b.portBit e z=true ↔ N.onPort e z)
  (clos : ∀e,((S.roads P H) e).internal=b.junctionBit (b.ruledTo e))
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {f : Interpolation (w.scheme o).graph Y} {host : Host Y b.Cells}
  (M : (w.scheme o).sheet.Data f (w.scheme o).b) (U' : (w.scheme o).sheet.Transport f host)

include hg hc hn H M U' hx ports clos in
theorem stock_row_wins (fV : ∀z,Fintype (C.panel z).V)
    (capV : ∀z,@Fintype.card (C.panel z).V (fV z)≤Fintype.card b.Nodes)
    (htree : TreeList (w.scheme o).graph (w.scheme o).trees (w.scheme o).W)
    (U : (w.scheme o).Pins) (K : (w.scheme o).Collars) (hd₀ : Coarse.delta (w.scheme o).b ≤ (w.scheme o).Δ)
    {axis : C.Axes} (stop : Scheme.Catalogue.Junctions.Stops axis (S.roads P H))
    (aug : Augmentation G (w.scheme o).graph) (inc : aug.inc=Sum.inl)
    (edge : ∀x y,G.Adj x y → (w.scheme o).graph.Adj (aug.inc x) (aug.inc y)) (anchors : P.Anchors)
    {cap power : ℕ} (hV : 2≤Fintype.card X) (hu : count (b:=b) (X:=X) ≤ Fintype.card X + cap)
    (hb : (w.scheme o).b≤cap) (hd : (w.scheme o).Δ≤cap) (he : Fintype.card b.Cells≤cap)
    (ht : Fintype.card b.Palette≤cap) (ha : (w.scheme o).auxiliary.card≤cap)
    (hW : (w.scheme o).W ≤ cap * levels (count (b:=b) (X:=X))^power) :
    ∃s∈b.scripts,(w.toCode p s o hx).Wins g (2*Polylog.factor cap power*(w.scheme o).D*Real.log (2*(Fintype.card X:ℝ))^(power+28)) := by
  let R:=w.scheme o
  let L:=w.listing b.standardPrint hx
  let link:=w.installedLinkage o p (S.roads P H) ports clos
  obtain ⟨s,u,stock,ord,nam,mt⟩:=w.emitted_script_exact o C fV capV
  let dsg:=w.emitted_drawing_matches o hx p (S.roads P H) ports clos s u nam ord b.standardWords.edges
  refine ⟨s,stock,w.wins_of_listed p s o hx hg hc hn _ ?_⟩
  intro t
  have sem:=S.listed_submit_with_decisions P H L.column (b.points xs) (b.points_complete hx) (w.renderMenu s)
    mt (w.extra_models o) (w.feed_models o) rfl (funext (w.mask_exact o hx)) M U' (Sum.inl o)
    L.visit L.full t g hg b.standardWords.edges b.standardWords_covers (univ : Finset C.Pick).toList
    (fun z=>mem_toList.mpr (mem_univ z)) htree U K hd₀ stop aug hc edge anchors link _ dsg
    hV hu hb hd he ht ha hW
  rw [inc] at sem
  exact sem

#print axioms stock_row_wins
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

end
end

section
-- SearchDrawingWinner

/-! Full uniform winning-code interface for a decoded physical drawing.
The only interpretation given to the computation is the truthful static
geometric input. The deterministic checks, tape and returned price are
outputs of the particular stock program. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 250000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Markers Adaptive Perturbation Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} [Fintype X] [DecidableEq X] [Fintype E₀] [DecidableEq E₀]
  {h D : ℕ} {b : Shape h} [Nonempty b.Cells] {g : Adj X} {xs : List X} {c : b.Clues X}
  (w : b.PreparedRow g xs c D) (p : Placement H₀ b) (o : X) (hx : ∀z,z∈xs) [Nonempty (TreeId (b:=b) (X:=X))]
  {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected) (hV : 2≤Fintype.card X)
  (d : w.Drawing o G)
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {f : Interpolation (w.scheme o).graph Y} {host : Host Y b.Cells}
  (M : (w.scheme o).sheet.Data f (w.scheme o).b) (U' : (w.scheme o).sheet.Transport f host)

include d M U' hx hg hc hV in
theorem Drawing.winning_script :
    ∃s∈b.scripts,(w.toCode p s o hx).Wins g (price h*D*Real.log (2*(Fintype.card X:ℝ))^31) := by
  obtain ⟨hu,hb,hd,he,ht,ha,hW⟩:=w.all_shape_allowance o
  have hn : 2≤count (b:=b) (X:=X):=by
    change 2≤Fintype.card (X ⊕ b.Nodes);rw [Fintype.card_sum];omega
  have delta : Coarse.delta (w.scheme o).b≤(w.scheme o).Δ:=by
    change Coarse.delta (directions h:ℝ)≤(extent h:ℝ);simp [Coarse.delta,extent]
  obtain ⟨s,mem,win⟩:=w.stock_row_wins p o hx hg hc hn d.port d.tracks d.tests d.onPort d.isClosed M U'
    d.panelsFinite d.panelCap d.forest d.pins d.collars delta d.stops d.augmented d.includeVertex d.adjacent d.anchors hV hu hb hd he ht ha hW
  refine ⟨s,mem,fun t ht=>?_⟩
  obtain ⟨z,hz,cut⟩:=win t ht
  exact ⟨z,hz,cut.trans (price_le (Nat.le_of_lt_succ b.level.isLt) hV)⟩

#print axioms Drawing.winning_script
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

end
end
