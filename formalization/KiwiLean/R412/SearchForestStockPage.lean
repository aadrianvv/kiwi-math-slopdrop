import KiwiLean.R412.SearchForestStreamCore
/-! Full raw owner and seam rows for one actual emitted shape. The physical
records retain their shape and owner addresses, and project to the original
list of semantic clues in its exact order. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
variable {h:ℕ} {X:Type}
structure SurveyRow (h:ℕ) (X:Type) where
  key:Shape h
  shapeId:ℕ
  ownerId:ℕ
  pegs:List (key.Nodes×X)
  sample:List (key.Seams×X)
  probe:List (key.Seams×X)
def SurveyRow.mean (o:X) (r:SurveyRow h X) : Σb:Shape h,b.Clues X :=
  ⟨r.key,pegFun o r.pegs,pegFun o r.sample,pegFun o r.probe⟩
def surveyEntry (b:Shape h) (i:ℕ)
    (x:(List (b.Nodes×X)×ℕ)×(List (b.Seams×X)×List (b.Seams×X))) : SurveyRow h X :=
  ⟨b,i,x.1.2,x.1.1,x.2.1,x.2.2⟩
def surveyPage (b:Shape h) (i:ℕ) (xs:List X) :=
  let S:=Executable.stock h;let p:=writtenWords xs (S.nodes b);let v:=writtenWords xs (S.seams b)
  let a:=stampRecords 0 p.1;let u:=crossRecords v.1 v.1;let t:=crossRecords a.1 u.1
  let m:=mapRecords (surveyEntry b i) t.1
  (m.1,p.2+v.2+a.2+u.2+t.2+m.2+8)
theorem surveyPage_val (b:Shape h) (i:ℕ) (xs:List X) :
    let S:=Executable.stock h;let p:=(writtenWords xs (S.nodes b)).1;let v:=(writtenWords xs (S.seams b)).1
    (surveyPage b i xs).1=(p.zipIdx ×ˢ (v ×ˢ v)).map (surveyEntry b i) := by
  simp only [surveyPage,mapRecords_val,crossRecords_val,stampRecords_val]
theorem surveyPage_mean (b:Shape h) (i:ℕ) (o:X) (xs:List X) :
    (surveyPage b i xs).1.map (SurveyRow.mean o)=(Executable.stock h).row o xs b := by
  let S:=Executable.stock h;let p:=(writtenWords xs (S.nodes b)).1;let v:=(writtenWords xs (S.seams b)).1
  have P:p.zipIdx.map (fun z=>pegFun o z.1)=words o xs (S.nodes b) := by
    calc _ = (p.zipIdx.map Prod.fst).map (pegFun o) := by rw [List.map_map];rfl
         _ = _ := by rw [List.zipIdx_map_fst];exact writtenWords_read ..
  let sides:=fun z:List (b.Seams×X)×List (b.Seams×X)=>(pegFun o z.1,pegFun o z.2)
  have V:(v ×ˢ v).map sides = words o xs (S.seams b) ×ˢ words o xs (S.seams b) := by
    have q:=projected_grid v v (pegFun o) (pegFun o) id
    change _=((v.map (pegFun o)) ×ˢ (v.map (pegFun o))).map id at q
    exact q.trans (by simp [v,writtenWords_read])
  have q:=projected_grid p.zipIdx (v ×ˢ v) (fun z=>pegFun o z.1) sides (fun z:b.Clues X=>(⟨b,z⟩:Σu:Shape h,u.Clues X))
  rw [P,V] at q
  rw [surveyPage_val,List.map_map];exact q
theorem surveyPage_index (b:Shape h) (i:ℕ) (o:X) (xs:List X) (r:SurveyRow h X)
    (hi:(Executable.stock h).shape[i]?=some b) (hr:r∈(surveyPage b i xs).1) :
    (Executable.stock h).shape[r.shapeId]?=some r.key ∧
    (words o xs ((Executable.stock h).nodes r.key))[r.ownerId]?=some (pegFun o r.pegs) := by
  rw [surveyPage_val] at hr; obtain ⟨⟨⟨p,j⟩,u,v⟩,mem,rfl⟩:=List.mem_map.mp hr
  have ep:=indexed_member (List.mem_product.mp mem).1
  refine ⟨hi,?_⟩
  change (words o xs ((Executable.stock h).nodes b))[j]?=some (pegFun o p)
  rw [←writtenWords_read o xs ((Executable.stock h).nodes b),List.getElem?_map,ep];rfl
theorem surveyPage_raw_address (b:Shape h) (i:ℕ) (xs:List X) (r:SurveyRow h X)
    (hr:r∈(surveyPage b i xs).1) : (writtenWords xs ((Executable.stock h).nodes r.key)).1[r.ownerId]?=some r.pegs := by
  rw [surveyPage_val] at hr;obtain ⟨⟨⟨p,j⟩,u,v⟩,mem,rfl⟩:=List.mem_map.mp hr
  exact indexed_member (List.mem_product.mp mem).1
#print axioms surveyPage_mean
#print axioms surveyPage_index
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

