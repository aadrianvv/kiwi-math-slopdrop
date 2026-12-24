import KiwiLean.R412.SearchTapeChosenTables
import KiwiLean.R412.SearchTapeReportStore
/-! Change to the original code's own menu and dictionaries on the
*same* published ReportStore. No clock or signal output is replaced. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Markers Stretch.Cone.Run Stretch Spread
variable {X V E:Type} {h:ℕ} [Fintype X] [DecidableEq X] {H:Diagram V E} {b:Shape h}
  {g:Adj X} {xs:List X} {c:b.Clues X} {D:ℕ} (w:b.PreparedRow g xs c D)
theorem source_menu_projection (p:Placement H b) (s:b.Script) [Nonempty b.Cells] (o:X) (hx:∀x,x∈xs) :
    (w.toCode p s o hx).chart=w.renderMenu s:=rfl
#print axioms source_menu_projection
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
namespace KiwiLean.R412.BitWork
open Routing Bump Bump.Exact Adaptive Adaptive.ExactLP Perturbation.Exact
variable {X I E L A:Type} {N m M:ℕ} {d:E→ℕ}
def reportedIn (f:Fintype X) (x:DecidableEq X) (e:Fintype E) (de:DecidableEq E) (a:Fintype A)
    (menu:Menu X I E A) (B:Tables X I L E N m d) (l:ℕ) (y:Point m) (t:Stage X M):Report X E M m:=
  letI : Fintype X:=f
  letI : DecidableEq X:=x
  letI : Fintype E:=e
  letI : DecidableEq E:=de
  letI : Fintype A:=a
  menu.report B l ⟨y,some t,0⟩ t
theorem reportedIn_transfer (f f':Fintype X) (x x':DecidableEq X) (e e':Fintype E)
    (de de':DecidableEq E) (a a':Fintype A) (menu menu':Menu X I E A) (B B':Tables X I L E N m d)
    (bm:menu=menu') (bt:B=B') (l:ℕ) (y:Point m) (t:Stage X M):
    reportedIn f x e de a menu B l y t=reportedIn f' x' e' de' a' menu' B' l y t:=by
  subst menu';subst B'
  obtain rfl : f'=f := Subsingleton.elim _ _
  obtain rfl : x'=x := Subsingleton.elim _ _
  obtain rfl : e'=e := Subsingleton.elim _ _
  obtain rfl : de'=de := Subsingleton.elim _ _
  obtain rfl : a'=a := Subsingleton.elim _ _
  rfl
variable {n:ℕ} {Y F:Type} {H:Diagram Y F} (C:Code (Fin n) H)
def codeReport (l:ℕ) (y:Point C.m) (t:Stage C.X M):=C.chart.report C.scales l ⟨y,some t,0⟩ t
theorem codeReport_from_source (menu:Menu C.X C.I C.E C.Λ) (B:Tables C.X C.I C.L C.E C.N C.m C.n)
    (bm:C.chart=menu) (bt:C.scales=B) (f:Fintype C.X) (x:DecidableEq C.X)
    (e:Fintype C.E) (de:DecidableEq C.E) (a:Fintype C.Λ) (l:ℕ) (y:Point C.m) (t:Stage C.X M):
    codeReport C l y t=reportedIn f x e de a menu B l y t:=
  reportedIn_transfer C.xFin f C.xDec x C.eFin e C.eDec de C.tFin a C.chart menu C.scales B bm bt l y t
#print axioms codeReport_from_source
end KiwiLean.R412.BitWork
