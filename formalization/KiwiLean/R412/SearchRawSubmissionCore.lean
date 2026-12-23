import KiwiLean.R412.SearchListedCore
import KiwiLean.R412.SearchWrittenReport
import KiwiLean.R412.SearchEmittedScript

/-! The listed finite experiment: compiles mutually dependent transport and semantic layers in one environment. -/

section
-- SearchStoredPanelProgram

/-! A homogeneous package for the actual printed code.  The data compared
are the finite scatter/gather tables, not functions on gigantic tape types.
The single fixed evaluation below performs the genuine raw verifier. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
namespace KiwiLean.R412.Routing
open Adaptive Bump.Exact Perturbation.Exact PrivateGrid Stretch.Cone.Run

structure StoredPanelProgram (V : Type) {V₀ E₀ : Type} (H : Diagram V₀ E₀) where
  X : Type
  E : Type
  Y : Type
  Z : Type
  I : Type
  A : Type
  Λ : Type
  L : Type
  ι : Type
  [xFin : Fintype X]
  [xDec : DecidableEq X]
  [eFin : Fintype E]
  [eDec : DecidableEq E]
  [yFin : Fintype Y]
  [yDec : DecidableEq Y]
  [zFin : Fintype Z]
  [zDec : DecidableEq Z]
  [tFin : Fintype Λ]
  [pFin : Fintype ι]
  [pDec : DecidableEq ι]
  j : ℕ
  l : ℕ
  w : ℕ
  N : ℕ
  m : ℕ
  n : E → ℕ
  split : H.Split Y
  diagram : Diagram Y split.Gap
  vertex : Y → X ⊕ Z
  send : V → X ⊕ Z
  print : Blueprint X E A split.Gap Z
  chart : Menu X I E Λ
  scales : Tables X I L E N m n
  problem : Adaptive.System ι m
  order : List ι
  bits : ℕ
  base : X
  aux : Finset X
  pos : 0<4096*j

attribute [instance] StoredPanelProgram.xFin StoredPanelProgram.xDec StoredPanelProgram.eFin
  StoredPanelProgram.eDec StoredPanelProgram.yFin StoredPanelProgram.yDec StoredPanelProgram.zFin
  StoredPanelProgram.zDec StoredPanelProgram.tFin StoredPanelProgram.pFin StoredPanelProgram.pDec
variable {V V₀ E₀ : Type} {H : Diagram V₀ E₀}
namespace StoredPanelProgram
variable (P : StoredPanelProgram V H)
abbrev Tape := Supply P.X P.E (4096*P.j) P.N P.m P.l (2^P.w)
  (RandomClock.attempts (Fintype.card P.X) (4096*P.j) P.N P.m) (2*(P.l+4))

def withInputs (a : Tables P.X P.I P.L P.E P.N P.m P.n) (b : Adaptive.System P.ι P.m) (c : Finset P.X) :
    StoredPanelProgram V H := {P with scales:=a,problem:=b,aux:=c}

theorem withInputs_id : P.withInputs P.scales P.problem P.aux=P := rfl

variable [Fintype V] [DecidableEq V] [Fintype E₀] [DecidableEq E₀]
def run (g:Adj V) (t : P.Tape) := P.print.submit P.chart P.scales P.problem P.order P.bits P.base
  P.aux P.diagram P.vertex g P.send P.pos t

def Good (g:Adj V) (K:ℝ) := GuaranteesPrice (P.run g) K
end StoredPanelProgram

def Code.stored (C : Code V H) : StoredPanelProgram V H where
  X:=C.X
  E:=C.E
  Y:=C.Y
  Z:=C.Z
  I:=C.I
  A:=C.A
  Λ:=C.Λ
  L:=C.L
  ι:=C.ι
  j:=C.j
  l:=C.l
  w:=C.w
  N:=C.N
  m:=C.m
  n:=C.n
  split:=C.split
  diagram:=C.diagram
  vertex:=C.vertex
  send:=C.includeV
  print:=C.print
  chart:=C.chart
  scales:=C.scales
  problem:=C.problem
  order:=C.order
  bits:=C.bits
  base:=C.base
  aux:=C.aux
  pos:=C.positive

theorem Code.wins_of_stored [Fintype V] [DecidableEq V] [Fintype E₀] [DecidableEq E₀]
    (C : Code V H) (g:Adj V) (K:ℝ) (yes:C.stored.Good g K) : C.Wins g K :=
  C.wins_of_submission g K yes

#print axioms Code.wins_of_stored
end KiwiLean.R412.Routing

end

section
-- SearchPrintedPanelProgram

/-! The two program records differ in exactly the three finite input tables
identified by checked geometry. No tape or result function is synthesized. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Bump.Exact Perturbation Perturbation.Exact Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} [Fintype X] [DecidableEq X]
  {h D : ℕ} {b : Shape h} {g : Adj X} {xs : List X} {c : b.Clues X}
  (w : b.PreparedRow g xs c D) (p : Placement H₀ b) (s:b.Script) (o : X) (hx : ∀z,z∈xs)

def panelWith (T : Tables (b.Points (X:=X)) w.Label b.RawRays b.Cells (levelCount (b:=b) (X:=X)) w.numCols (b.rowSteps g c D w.tag))
    (P₀ : Adaptive.System w.Row w.numCols) (U : Finset (b.Points (X:=X))) : StoredPanelProgram X H₀ where
  X:=b.Points (X:=X)
  E:=b.Cells
  Y:=p.Y
  Z:=p.Fresh
  I:=w.Label
  A:=Pick s
  Λ:=Test (X:=X) s
  L:=b.RawRays
  ι:=w.Row
  j:=ScaleTable.depth (count (b:=b) (X:=X)) (directions h)
  l:=levels (count (b:=b) (X:=X))
  w:=Nat.clog 2 (4*(count (b:=b) (X:=X))^2)
  N:=levelCount (b:=b) (X:=X)
  m:=w.numCols
  n:=b.rowSteps g c D w.tag
  split:=p.split
  diagram:=p.split.diagram.turn p.flip
  vertex:=p.onSource
  send:=Sum.inl ∘ Sum.inl
  print:=w.renderPlan s p b.standardWords.edges (rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o).source.1
  chart:=w.renderMenu s
  scales:=T
  problem:=P₀
  order:=(w.listing b.standardPrint hx).visit
  bits:=w.rawWidth
  base:=Sum.inl o
  aux:=U
  pos:=Nat.mul_pos (by decide) (ScaleTable.depth_pos (directions h) (Fintype.card_pos_iff.mpr ⟨Sum.inl o⟩))

def printedPanel : StoredPanelProgram X H₀ :=
  w.panelWith p s o hx (w.rawTables b.standardWords (Route.candidates b.RawRays) o (w.listing b.standardPrint hx).column.toEmbedding)
    (w.printedMatrix b.standardPrint hx o) ((b.points xs).filter extra).toFinset

theorem code_panel [Nonempty b.Cells] : (w.toCode p s o hx).stored=w.printedPanel p s o hx := rfl

variable [Nonempty (TreeId (b:=b) (X:=X))]
def geometricPanel : StoredPanelProgram X H₀ :=
  let R:=w.scheme o
  let L:=w.listing b.standardPrint hx
  let T:=R.listedTables L.column (b.points xs)
  let P₀:=R.sheet.matrix (m:=w.numCols) L.column.toEmbedding
  w.panelWith p s o hx T P₀ R.auxiliary

theorem checked_panel {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hn : 2 ≤ count (b:=b) (X:=X)) : w.printedPanel p s o hx = w.geometricPanel p s o hx := by
  let R:=w.scheme o
  let L:=w.listing b.standardPrint hx
  let Q:=w.rawTables b.standardWords (Route.candidates b.RawRays) o L.column.toEmbedding
  have tab : Q=R.listedTables L.column (b.points xs):=w.rawTables_numbered hg hc hx hn o L.column.toEmbedding
  have mat:=w.printedMatrix_exact hg hc hx hn o
  have aux:=w.listed_auxiliary o hx
  change w.panelWith p s o hx Q (w.printedMatrix b.standardPrint hx o) ((b.points xs).filter extra).toFinset =
    w.panelWith p s o hx (R.listedTables L.column (b.points xs)) (R.sheet.matrix L.column.toEmbedding) R.auxiliary
  exact (congrArg₂ (fun T P₀=>w.panelWith p s o hx T P₀ ((b.points xs).filter extra).toFinset) tab mat).trans
    (congrArg (w.panelWith p s o hx (R.listedTables L.column (b.points xs)) (R.sheet.matrix L.column.toEmbedding)) aux)

theorem wins_of_listed [Nonempty b.Cells] [Fintype E₀] [DecidableEq E₀] {G : SimpleGraph X}
    (hg : Represents g G) (hc : G.Connected) (hn : 2 ≤ count (b:=b) (X:=X)) (cap : ℝ)
    (yes : (w.geometricPanel p s o hx).Good g cap) : (w.toCode p s o hx).Wins g cap := by
  apply (w.toCode p s o hx).wins_of_stored g cap
  rw [w.code_panel p s o hx,w.checked_panel p s o hx hg hc hn]
  exact yes

#print axioms code_panel
#print axioms checked_panel
#print axioms wins_of_listed
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

end
end
