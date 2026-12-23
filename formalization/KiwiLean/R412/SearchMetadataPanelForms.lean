import KiwiLean.R412.SearchPanelScripts
import KiwiLean.R412.SearchForestPegWords
import KiwiLean.R412.SearchForestSerialTape

/-! A genuinely finite host-side panel dictionary, not a callback on
arbitrary vertices. Store every field of a safe form as finite arrays.
Only the colour test reads the input-dependent point table. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter Perturbation.Exact
variable {E X B : Type} {n m k v e l cap:ℕ}
noncomputable def rows1 {A J:Type} [Fintype J] (f:J→A) := Finset.univ.toList.map (fun j=>(j,f j))
theorem rows1_read {A J:Type} [Fintype J] [DecidableEq J] (f:J→A) (d:A) (i:J) :
    (pegRead d i (rows1 f)).1=f i := pegRead_on d f _ i (Finset.mem_toList.mpr (Finset.mem_univ _))
theorem rows1_cost {A J:Type} [Fintype J] [DecidableEq J] (f:J→A) (d:A) (i:J) :
    (pegRead d i (rows1 f)).2≤3*Fintype.card J+1 := by
  simpa only [rows1,List.length_map,Finset.length_toList,Finset.card_univ] using pegRead_work d i (rows1 f)
structure FormCells (E:Type) (n m k:ℕ) where
  side:List ((Fin m×Fin n)×Bool)
  u:List (Fin m×Fin n)
  v:List (Fin m×Fin n)
  base:List (Fin m×E)
  reverse:List (Fin m×Bool)
  back:List (Fin m×Bool)
  front:List (Fin m×Bool)
  root:Fin n
  leaf:List (Fin k×Fin n)
  g:Fin m
  a:Fin k
  b:Fin k
  firstEdge:E
noncomputable def freezeForm (f:PanelForms.Form E n m k) : FormCells E n m k :=
  let ⟨s,u,v,b,r,bk,fr,o,w,j,x,y⟩:=f
  ⟨rows1 (fun t:Fin m×Fin n=>s t.1 t.2),rows1 u,rows1 v,rows1 b,rows1 r,rows1 bk,rows1 fr,o,rows1 w,j,x,y,b j⟩
def thawForm (s:FormCells E n m k) : PanelForms.Form E n m k :=
  (fun f x=>(pegRead false (f,x) s.side).1,fun f=>(pegRead s.root f s.u).1,fun f=>(pegRead s.root f s.v).1,
   fun f=>(pegRead s.firstEdge f s.base).1,fun f=>(pegRead false f s.reverse).1,fun f=>(pegRead false f s.back).1,
   fun f=>(pegRead false f s.front).1,s.root,fun j=>(pegRead s.root j s.leaf).1,s.g,s.a,s.b)
theorem freezeForm_spec (f:PanelForms.Form E n m k) : thawForm (freezeForm f)=f := by
  rcases f with ⟨s,u,v,b,r,bk,fr,o,w,j,x,y⟩
  simp only [thawForm,freezeForm,rows1_read]
/-- All indices appearing here are fixed host names. An explicit uniform
total bound for every scan, including the side matrix. -/
theorem freezeForm_cost (f:PanelForms.Form E n m k) (j:Fin m) (x:Fin n) (a:Fin k) :
    let s:=freezeForm f
    (pegRead false (j,x) s.side).2+(pegRead s.root j s.u).2+(pegRead s.root j s.v).2+
      (pegRead s.firstEdge j s.base).2+(pegRead false j s.reverse).2+
      (pegRead false j s.back).2+(pegRead false j s.front).2+(pegRead s.root a s.leaf).2≤
      (3*(m*n)+1)+6*(3*m+1)+(3*k+1) := by
  rcases f with ⟨t,u,v,b,r,bk,fr,o,w,g,y,z⟩
  dsimp only [freezeForm]
  have A:=rows1_cost (fun p:Fin m×Fin n=>t p.1 p.2) false (j,x)
  have U:=rows1_cost u o j; have V:=rows1_cost v o j; have B:=rows1_cost b (b g) j
  have R:=rows1_cost r false j; have K:=rows1_cost bk false j; have F:=rows1_cost fr false j
  have L:=rows1_cost w o a
  simp only [Fintype.card_prod,Fintype.card_fin] at A U V B R K F L
  omega
def tagTest [DecidableEq B] (t:X→B×ℕ) (colour:B) (j:X) (width:ℕ) :=
  let v:=t j;(decide (v.1=colour),v.2+width+4)
noncomputable def physicalName [DecidableEq B] (s:PanelForms.Script B E v e l cap) (tag:X→B×ℕ) (width:ℕ) (j:Fin s.1.val) :=
  let p:=s.2 j;let f:=p.2.val.2.2.2
  PanelForms.interpret (thawForm (freezeForm f)) (fun x=>(tagTest tag p.1 x width).1)
theorem physicalName_spec [DecidableEq B] (s:PanelForms.Script B E v e l cap) (tag:X→B×ℕ) (width:ℕ) (j:Fin s.1.val) :
    physicalName s tag width j=PanelForms.selector s (fun x=>(tag x).1) j := by
  simp only [physicalName,freezeForm_spec]
  rfl
#print axioms freezeForm_spec
#print axioms freezeForm_cost
#print axioms physicalName_spec
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
