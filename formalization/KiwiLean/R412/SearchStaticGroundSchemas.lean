import KiwiLean.R412.SearchStaticNameOrders
import KiwiLean.R412.SearchPrintedLP
import KiwiLean.R412.SearchForestAllPrepared

/-! ## SearchStaticBaseNames -/
section
/-! Construct the tree/pin/vertex label names concretely, in the order of
the original source, using actual stored degree counts for the variable
fibres. Deduplication changes none of these real names. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter
def readGround {A:Type} (w:ℕ) (as:List A) : NameList A :=
  let v:=mapRecords id as;(v.1,v.2*(w+3)+2)
theorem readGround_eq {A:Type} (w:ℕ) (as:List A) : (readGround w as).1=as:=by
  simp only [readGround,mapRecords_val,List.map_id_fun,id_eq]
theorem readGround_bound {A:Type} (w:ℕ) (as:List A) (L:as.length≤w) :
    nameLoad (readGround w as)≤nameBound w 4 := by
  change (mapRecords id as).1.length+((mapRecords id as).2*(w+3)+2)≤(w+16)^4
  rw [mapRecords_val,List.length_map,mapRecords_cost]
  calc _ ≤ w+((4*w+1)*(w+3)+2):=by gcongr
       _ ≤ _ := by nlinarith only [Nat.zero_le (w^3),Nat.zero_le (w^4),Nat.zero_le (w^2)]
@[instance_reducible] def boundNames {A:Type} (w k:ℕ) (P:Printed A) (s:NameList A) (e:s.1=P.names) (t:nameLoad s≤nameBound w k) : ReadyNames w A P k:=⟨s,e,t⟩
variable {h n D:ℕ} (b:Shape h)
def groundPoints (fee:ℕ) (source:ℕ×ℕ) (S:source.1=n) :=
  branchNames fee (ordinalNames source S fee) (readGround fee (Executable.rawNodes b))
theorem groundPoints_val (fee:ℕ) (source:ℕ×ℕ) (S:source.1=n) :
    (groundPoints b fee source S).1=b.points (List.finRange n) := by
  simp only [groundPoints,branch_val,ordinalNames_val,readGround_eq,Shape.points]
variable {b} {g:Stretch.Cone.Run.Adj (Fin n)} {c:b.Clues (Fin n)}
  (w:b.PreparedRow g (List.finRange n) c D)
noncomputable def pinNames (fee:ℕ) (deg:(e:b.Cells)→ℕ×ℕ) (H:∀e,(deg e).1=b.rowSteps g c D w.tag e+1) :=
  nestedNames fee Sigma.mk (readGround fee b.standardWords.edges) (fun e=>ordinalNames (deg e) (H e) fee)
theorem pinNames_val (fee:ℕ) (deg:(e:b.Cells)→ℕ×ℕ) (H:∀e,(deg e).1=b.rowSteps g c D w.tag e+1) :
    (pinNames w fee deg H).1=w.pinList b.standardWords := by
  rw [pinNames,nested_val,readGround_eq];simp only [ordinalNames_val];rfl
noncomputable def labelNames (fee:ℕ) (deg:(e:b.Cells)→ℕ×ℕ) (H:∀e,(deg e).1=b.rowSteps g c D w.tag e+1)
    (trees:ℕ×ℕ) (T:trees.1=Shape.PreparedRow.count (b:=b) (X:=Fin n)^2) (pts:NameList (b.Points (X:=Fin n))) : NameList w.Label :=
  let treeRuns:=ordinalNames trees T fee
  let pairs:=nestedNames fee Prod.mk treeRuns (fun _=>pts)
  nestedNames fee Prod.mk (pinNames w fee deg H) (fun _=>pairs)
theorem labelNames_val (fee:ℕ) (deg:(e:b.Cells)→ℕ×ℕ) (H:∀e,(deg e).1=b.rowSteps g c D w.tag e+1)
    (trees:ℕ×ℕ) (T:trees.1=Shape.PreparedRow.count (b:=b) (X:=Fin n)^2) (pts:NameList (b.Points (X:=Fin n)))
    (P:pts.1=b.points (List.finRange n)) : (labelNames w fee deg H trees T pts).1=w.labelList b.standardWords := by
  classical
  have E:b.standardWords.edges.Nodup:=Finset.nodup_toList _
  have K:(w.pinList b.standardWords).Nodup:=E.sigma (fun _=>List.nodup_finRange _)
  have Z:((w.pinList b.standardWords) ×ˢ ((List.finRange (Shape.PreparedRow.count (b:=b) (X:=Fin n)^2)) ×ˢ b.points (List.finRange n))).Nodup:=
    K.product ((List.nodup_finRange _).product (points_unique b _ (List.nodup_finRange n)))
  unfold Shape.PreparedRow.labelList
  trans (w.pinList b.standardWords ×ˢ ((List.finRange (Shape.PreparedRow.count (b:=b) (X:=Fin n)^2)) ×ˢ b.points (List.finRange n)))
  · simp only [labelNames,nested_val,ordinalNames_val,pinNames_val,P];rfl
  · symm
    let names:List w.Label:=w.pinList b.standardWords ×ˢ ((List.finRange (Shape.PreparedRow.count (b:=b) (X:=Fin n)^2)) ×ˢ b.points (List.finRange n))
    have unchanged (ord:DecidableEq w.Label) : @List.dedup w.Label ord names=names:=@List.Nodup.dedup w.Label ord names Z
    exact unchanged _
#print axioms groundPoints_val
#print axioms labelNames_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

end


/-! ## SearchStaticBaseCaps -/
section
/-! Raw ordinal/vertex, rooted pin and tree-label arrays each have a fixed
degree bound independently of which (possibly wrong) viable row supplied
the local sizes. Each local size tape is read before its range is generated. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
theorem ordinal_load (r:ℕ×ℕ) {n:ℕ} (e:r.1=n) (w:ℕ) (nL:n≤w) (fee:r.2≤w) :
    nameLoad (ordinalNames r e w)≤nameBound w 4 :=
  letI : RangeWithin w n:=⟨r,e,fee,nL⟩
  (inferInstance : ReadyNames w (Fin n) inferInstance 4).fee
variable {h n D:ℕ} {b:Shape h} {g:Stretch.Cone.Run.Adj (Fin n)} {c:b.Clues (Fin n)}
  (w:b.PreparedRow g (List.finRange n) c D)
theorem groundPoints_load (b:Shape h) (fee:ℕ) (source:ℕ×ℕ) (S:source.1=n) (N:n≤fee) (C:source.2≤fee)
    (NODES:(Executable.rawNodes b).length≤fee) : nameLoad (groundPoints b fee source S)≤nameBound fee 12 :=
  branch_bound fee _ _ 4 4 (ordinal_load source S fee N C) (readGround_bound fee _ NODES)
theorem pinNames_load (fee:ℕ) (deg:(e:b.Cells)→ℕ×ℕ) (H:∀e,(deg e).1=b.rowSteps g c D w.tag e+1)
    (E:b.standardWords.edges.length≤fee) (CAP:∀e,(deg e).1≤fee ∧ (deg e).2≤fee) :
    nameLoad (pinNames w fee deg H)≤nameBound fee 12 :=
  nested_bound fee _ _ _ 4 4 (readGround_bound fee _ E) (fun e=>ordinal_load (deg e) (H e) fee ((H e) ▸ (CAP e).1) (CAP e).2)
theorem labelNames_load (fee:ℕ) (deg:(e:b.Cells)→ℕ×ℕ) (H:∀e,(deg e).1=b.rowSteps g c D w.tag e+1)
    (trees:ℕ×ℕ) (T:trees.1=Shape.PreparedRow.count (b:=b) (X:=Fin n)^2) (pts:NameList (b.Points (X:=Fin n)))
    (E:b.standardWords.edges.length≤fee) (CAP:∀e,(deg e).1≤fee ∧ (deg e).2≤fee)
    (TS:trees.1≤fee) (TF:trees.2≤fee) (P:nameLoad pts≤nameBound fee 12) :
    nameLoad (labelNames w fee deg H trees T pts)≤nameBound fee 36 := by
  apply nested_bound fee _ _ _ 12 20 (pinNames_load w fee deg H E CAP)
  intro x;exact nested_bound fee _ _ _ 4 12 (ordinal_load trees T fee (T ▸ TS) TF) (fun _=>P)
#print axioms labelNames_load
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

end


/-! ## SearchStaticLPAlphabet -/
section
/-! Genuine row-occurrence and column-name expansion for precisely the two
fixed LP schemas. Both dimensions can grow. The exponent is uniform in
both dimensions, the local site counts, and all ground alphabet orders. -/
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
namespace Plan
variable {w a b:ℕ} {A B:Type} {pa:Printed A} {pb:Printed B}
@[instance_reducible] def sum (r:ReadyNames w A pa a) (z:ReadyNames w B pb b) :
    ReadyNames w (A⊕B) (Printed.sumOrder pa pb) (a+b+4) where
  run:=branchNames w r.run z.run
  eq_names:=by rw [branch_val,r.eq_names,z.eq_names];rfl
  fee:=branch_bound w _ _ a b r.fee z.fee
@[instance_reducible] def pair (r:ReadyNames w A pa a) (z:ReadyNames w B pb b) :
    ReadyNames w (A×B) (Printed.pairOrder pa pb) (a+b+4) where
  run:=nestedNames w Prod.mk r.run (fun _=>z.run)
  eq_names:=by rw [nested_val,r.eq_names,z.eq_names];rfl
  fee:=nested_bound w _ _ _ a b r.fee (fun _=>z.fee)
@[instance_reducible] def family {F:A→Type} {pk:∀x,Printed (F x)} (r:ReadyNames w A pa a)
    (z:∀x,ReadyNames w (F x) (pk x) b) : ReadyNames w (Sigma F) (Printed.sigmaOrder pa pk) (a+b+4) where
  run:=nestedNames w Sigma.mk r.run (fun x=>(z x).run)
  eq_names:=by rw [nested_val,r.eq_names];simp only [(z _).eq_names];rfl
  fee:=nested_bound w _ _ _ a b r.fee (fun x=>(z x).fee)
@[instance_reducible] def opt (r:ReadyNames w A pa a) :
    ReadyNames w (Option A) (@Printed.instOption A pa) (a+0+4) := by
  letI : Printed A:=pa
  letI : ReadyNames w A pa a:=r
  infer_instance
@[instance_reducible] def index (w n:ℕ) [RangeWithin w n] : ReadyNames w (Fin n) inferInstance 4:=inferInstance
end Plan
private theorem cheap_sum {a b w i j:ℕ} (C:a≤nameBound w i) (R:b≤nameBound w j) :
    a+b≤nameBound w (i+j+4) :=
  (show a+b≤200*(a+1)*(b+1)*(w+3) from by nlinarith only [Nat.zero_le (a*b),Nat.zero_le (a*b*w),Nat.zero_le (a*w),Nat.zero_le (b*w)]).trans (nameBound_dom C R)
section
variable (w:ℕ) (X I E L:Type) (steps:E→ℕ) (N m:ℕ) [px:Printed X] [pi':Printed I] [pe:Printed E] [pl:Printed L]
variable [ReadyNames w X px 8] [ReadyNames w I pi' 8] [ReadyNames w E pe 8] [ReadyNames w L pl 8]
variable [RangeWithin w (N+1)] [RangeWithin w m] [∀e,RangeWithin w (steps e+1)]
@[instance_reducible] private def colPlan : ReadyNames w (RawMatrix.Columns X I steps N) inferInstance 200 := by
  let x:= (inferInstance : ReadyNames w X px 8);let i:= (inferInstance : ReadyNames w I pi' 8)
  let e:= (inferInstance : ReadyNames w E pe 8);let v:=Plan.index w (N+1)
  let xx:= (Plan.pair x x)
  let xxx:= (Plan.pair x (Plan.pair x x))
  let core:= (Plan.sum (Plan.pair v xx) (Plan.pair v (Plan.pair v xxx)))
  let gauge:= (Plan.pair v (Plan.pair (Plan.opt (Plan.pair v x)) i))
  exact (Plan.sum (Plan.sum core gauge) (Plan.pair v (Plan.family e (fun y : E => (Plan.sum xx (Plan.pair (Plan.index w (steps y+1)) (Plan.sum x i)))))))
@[instance_reducible] private def rowPlan : ReadyNames w (RawMatrix.Rows X I L steps N m) inferInstance 974 := by
  let x:= (inferInstance : ReadyNames w X px 8);let i:= (inferInstance : ReadyNames w I pi' 8)
  let e:= (inferInstance : ReadyNames w E pe 8);let v:=Plan.index w (N+1)
  let l:= (inferInstance : ReadyNames w L pl 8);let z:=Plan.index w m;let u:=(inferInstance : ReadyNames w Unit inferInstance 2)
  let xx:= (Plan.pair x x)
  let xxx:= (Plan.pair x (Plan.pair x x))
  let ge:= (Plan.sum (Plan.sum i i) (Plan.sum (Plan.pair i xx) u))
  let mt:= (Plan.sum (Plan.sum xx xx) (Plan.sum x (Plan.sum xx xxx)))
  let lv:= (Plan.sum mt (Plan.sum xx (Plan.sum x ge)))
  let old:= (Plan.sum mt (Plan.sum xx ge))
  let blocks:= (Plan.sum (Plan.sum z z) (Plan.sum (Plan.pair v lv) (Plan.pair (Plan.pair v (Plan.pair v x)) old)))
  let ords:= (Plan.sum mt (Plan.sum xx (Plan.sum xx (Plan.sum xxx xxx))))
  let sc:= (Plan.sum x (Plan.sum x (Plan.sum x (Plan.sum x (Plan.sum xx (Plan.sum xx xx))))))
  exact (Plan.sum blocks (Plan.pair v (Plan.sum (Plan.family e (fun y : E => (Plan.sum ords (Plan.pair (Plan.index w (steps y+1)) (Plan.sum sc ge))))) (Plan.pair x (Plan.pair x (Plan.opt l))))))
def alphabetColumns := (colPlan w X I E steps N).run
def alphabetRows := (rowPlan w X I E L steps N m).run
theorem alphabetColumns_order :
    (alphabetColumns w X I E steps N).1=Printed.list (RawMatrix.Columns X I steps N) := (colPlan w X I E steps N).eq_names
theorem alphabetRows_order :
    (alphabetRows w X I E L steps N m).1=RawMatrix.orderedRows X I steps N L m := (rowPlan w X I E L steps N m).eq_names
private theorem node_mono (w a b:ℕ) (H:a≤b) : nameBound w a≤nameBound w b :=
  Nat.pow_le_pow_right (show 0<w+16 by omega) H
theorem alphabetColumns_cap : nameLoad (alphabetColumns w X I E steps N)≤nameBound w 4096 :=
  (colPlan w X I E steps N).fee.trans (node_mono w 200 4096 (by decide))
theorem alphabetRows_cap : nameLoad (alphabetRows w X I E L steps N m)≤nameBound w 4096 :=
  (rowPlan w X I E L steps N m).fee.trans (node_mono w 974 4096 (by decide))
end
theorem alphabet_uniform :
    ∃k:ℕ,∀(w:ℕ)(X I E L:Type)(steps:E→ℕ)(N m:ℕ)
      [px:Printed X] [pi':Printed I] [pe:Printed E] [pl:Printed L]
      [ReadyNames w X px 8] [ReadyNames w I pi' 8] [ReadyNames w E pe 8] [ReadyNames w L pl 8]
      [RangeWithin w (N+1)] [RangeWithin w m] [∀e,RangeWithin w (steps e+1)],
      nameLoad (alphabetColumns w X I E steps N)+nameLoad (alphabetRows w X I E L steps N m)≤nameBound w k := by
  refine ⟨4096+4096+4,?_⟩;intro w X I E L steps N m px pi' pe pl rx ri re rl nR mR sites
  exact cheap_sum (alphabetColumns_cap w X I E steps N) (alphabetRows_cap w X I E L steps N m)
#print axioms alphabetRows_order
#print axioms alphabet_uniform
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

end
