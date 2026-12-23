import KiwiLean.R412.SearchStaticCountRails
/-! ## SearchStaticAcceptedValue -/
section
/-! Genuine physical constructor of an accepted row. Its coloured point
function is read from the generated table, not selected from an existence
proof about the old solver. Proofs of agreement carry no runtime data. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 420000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h n:ℕ} {V E:Type}
private theorem old_emission {X:Type} [Fintype X] [DecidableEq X] (H:Diagram V E) (g:Adj X) (o:X)
    (xs:List X) (hx:∀x,x∈xs) (i:Input h X) (yes:(program (H₀:=H) g o xs hx i).isSome=true) :
    ∃w,i.1.2.1.prepareRow g xs i.1.2.2 i.1.1.val=some w := by
  classical
  cases P:placementBook H i.1.2.1 with
  | none=>simp [program,P] at yes
  | some p=>
    by_cases C:Nonempty i.1.2.1.Cells
    · cases W:i.1.2.1.prepareRow g xs i.1.2.2 i.1.1.val with
      | none=>simp [program,P,C,W] at yes
      | some w=>exact ⟨w,rfl⟩
    · simp [program,P,C] at yes
theorem gate_row (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (scr:z.2.key.Script)
    (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G)
    (yes:(physicalGate H rows o z).1=true):
    ∃w,z.2.key.prepareRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val=some w :=
  old_emission H _ o _ List.mem_finRange ⟨serialMean o z,scr⟩ ((physical_gate_exact H rows o z hz scr G g).mp yes)
def outputFun (b:Shape h) (t:TagTable b n) (base:b.Palette) (x:b.Points (X:=Fin n)) := (pegRead (base,0) x t).1
theorem outputFun_exact (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n) (base:z.2.key.Palette)
    (tt:(tagCells rows o z).1=some t)
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (W:z.2.key.prepareRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val=some w) :
    outputFun z.2.key t base=w.output := by
  have K:=tagCells_val rows o z;rw [tt,emitted_colour _ _ _ _ _ w W] at K
  cases Option.some.inj K
  funext x;exact pegRead_on (base,0) w.output _ x (z.2.key.points_complete List.mem_finRange x)
structure Recovered (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n) (base:z.2.key.Palette) where
  w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val
  original:z.2.key.prepareRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val=some w
  tag:∀x,(readTagAt z.2.key t base x).1=w.tag x
private theorem same_prepared {X:Type} [Fintype X] [DecidableEq X] (b:Shape h) {g:Adj X} {xs:List X} {c:b.Clues X} {D:ℕ}
    {a v:b.PreparedRow g xs c D} (E:a.output=v.output) : a=v := by
  cases a;cases v;cases E;rfl
def cooked (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n) (base:z.2.key.Palette)
    (tt:(tagCells rows o z).1=some t)
    (existsRow:∃w,z.2.key.prepareRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val=some w) :
    Recovered rows o z t base := by
  let f:=outputFun z.2.key t base
  have good:z.2.key.rowChecks (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val (fun x=>(f x).1):=by
    obtain ⟨w,W⟩:=existsRow;have E:f=w.output:=outputFun_exact rows o z t base tt w W;rw [E];exact w.ok
  let w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val:=⟨f,good⟩
  refine ⟨w,?_,fun _=>rfl⟩
  obtain ⟨u,U⟩:=existsRow;have E:f=u.output:=outputFun_exact rows o z t base tt u U
  rw [U];exact congrArg some (same_prepared z.2.key E.symm)
#print axioms gate_row
#print axioms cooked
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end


/-! ## SearchStaticEmitRecord -/
section
/-! An actual total per-record rendering algorithm. Failed candidates emit
no LP; successful ones construct the row from physical tag scans, then use
the entire signed-word writer. Only fixed-host advice is nonuniform. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h n:ℕ} {V E:Type}
def fixedNamePower (h:ℕ) := Classical.choose (actual_name_cap h)
theorem realCap (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hr:rows.length≤n^2)
    (hz:z∈(storedSerial h (List.finRange n)).1) (r:z.2.key.Nodes) (t:TagTable z.2.key n)
    (he:(Executable.rawNodes z.2.key).head?=some r) (ht:(tagCells rows o z).1=some t)
    (v:Recovered rows o z t (z.2.key.pegTag r)) :
    v.w.GroundCaps (readNameCounts rows o z v.w t (z.2.key.pegTag r) v.tag) ((n+2)^fixedNamePower h) := by
  obtain ⟨r',t',s,u,_,C⟩:=Classical.choose_spec (actual_name_cap h) n rows o z hr hz v.w v.original
  have E:r'=r:=Option.some.inj (s.symm.trans he);have T:t'=t:=Option.some.inj (u.symm.trans ht)
  cases E;cases T;exact C
theorem physical_table_length (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (ht:(tagCells rows o z).1=some t) : t.length≤n+4*h := by
  let b:=z.2.key;have H:=tagCells_val rows o z;rw [ht] at H
  cases Q:b.colourTable (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val with
  | none=>rw [Q] at H;contradiction
  | some f=>
    rw [Q] at H;have E:=congrArg List.length (Option.some.inj H)
    rw [List.length_map] at E
    have S: (b.points (List.finRange n)).length=Fintype.card (b.Points (X:=Fin n)):=
      listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n))
    exact E.le.trans (S.le.trans (by simpa only [Fintype.card_fin] using augmented_size b (Fin n)))
#print axioms realCap
#print axioms physical_table_length
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
