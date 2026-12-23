import KiwiLean.R412.SearchStaticFieldOriginal
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
universe u v w y
private theorem choose_if_present {C:Type w} {B:Type y} (f:C→B) (v:Option C) : (if v.isSome then v.map f else none)=v.map f := by cases v <;> rfl
theorem witnessedRead {A:Type u} {C:Type w} {B:Type y} (cell:Option A) (run:Option C) (read:A→B) (out:C→B)
    (yes:∀a,cell=some a→∃c,run=some c ∧ read a=out c) :
    cell.map read=(if cell.isSome then run.map out else none) := by
  cases cell with
  | none=>rfl
  | some a=>
    obtain ⟨c,eq,val⟩:=yes a rfl
    cases eq;exact congrArg some val
/-- Order and rejection flags determine the full observed list once every genuinely present cell is identified. -/
theorem orderedObservations {A:Type u} {I:Type v} {C:Type w} {B:Type y}
    (xs:List A) (names:List I) (name:A→I) (flag:A→Bool) (read:A→Option B) (run:I→Option C) (decode:C→B)
    (flags:xs.map (fun x=>(name x,flag x))=names.map (fun i=>(i,(run i).isSome)))
    (cells:∀x∈xs,read x=(if flag x then (run (name x)).map decode else none)) :
    xs.map (fun x=>(name x,read x))=names.map (fun i=>(i,(run i).map decode)) := by
  let f:=fun p:I×Bool=>(p.1,if p.2 then (run p.1).map decode else none)
  calc _ = (xs.map (fun x=>(name x,flag x))).map f := by
            rw [List.map_map];apply List.map_congr_left;intro x hx
            exact congrArg (Prod.mk (name x)) (cells x hx)
       _ = (names.map (fun i=>(i,(run i).isSome))).map f := congrArg (List.map f) flags
       _ = _ := by
            rw [List.map_map];apply List.map_congr_left;intro i _
            exact congrArg (Prod.mk i) (choose_if_present decode (run i))
#print axioms orderedObservations
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
