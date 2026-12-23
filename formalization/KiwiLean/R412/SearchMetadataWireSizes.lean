import KiwiLean.R412.SearchMetadataExpectedPage
import KiwiLean.R412.SearchMetadataOrdinalPage
import KiwiLean.R412.SearchMetadataImageGround
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 320000
set_option quotPrecheck false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
local notation "PG" => a.expectedPage H scr p
local notation "SS" => (PG).img
local notation "DD" => ((SS).ordinals (PG).keys).1
private theorem cellLen {X:Type} (l:List X) (f:X→Bool×ℕ) (k:ℕ):
    (flagCells l f k).1.length=l.length:=by simp only [flagCells,wholeList_val,List.length_map]
private theorem crossLen {X Y:Type} (l:List X) (p:List Y) (f:X→Y→Bool×ℕ) (k:ℕ):
    (pairFlagCells l p f k).1.length=l.length*p.length:=by
  simp only [pairFlagCells,cellLen,crossRecords_val,List.length_product]
theorem metadata_flag_sizes :
    (SS).labels.bits.length=a.cache.labels.1.length ∧ (SS).labels.point.length=a.cache.labels.1.length*a.m ∧
    (SS).guards.allowed.length=a.cache.edges.1.length*a.m ∧
    (SS).guards.frozen.length=a.cache.edges.1.length*a.m ∧ (SS).guards.aux.length≤a.m :=by
  let b:=a.z.2.key;let t:=readTagAt b a.t a.base
  let rad:=savedRad (buildAxisRows a.rows a.o a.z a.t a.base a.d).1 a.d
  let u:=(unaryMul 20000 (distanceCash h b.level.val a.z.1.val).1).1
  have B:=snapshot_aux_list a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  refine ⟨cellLen ..,crossLen ..,?_,?_,?_⟩
  · exact crossLen a.cache.edges.1 a.cache.points.1 (fun e x=>b.supportRead t e x a.d) a.d
  · exact crossLen a.cache.edges.1 a.cache.points.1 (b.frozenRead rad t a.cache.rays.1 u a.d) a.d
  · exact (congrArg List.length B).le.trans (List.length_filter_le ..)
theorem metadata_live_sizes :
    (DD).xs.data.length=a.m ∧ (DD).ls.data.length=a.cache.labels.1.length ∧
    (DD).es.data.length=Fintype.card a.z.2.key.Cells ∧ (SS).width=a.d ∧ (SS).tags.length≤a.n+4*h:=by
  let O:=(SS).ordinals_spec (PG).keys
  have L:(DD).ls.data.length=(SS).labels.bits.length:=(congrArg List.length O.2.1).trans (List.length_map ..)
  have E:(DD).es.data.length=Fintype.card a.z.2.key.Cells:=(Fintype.card_fin _).symm.trans (Fintype.card_congr (DD).es.equiv)
  exact ⟨rfl,L.trans (a.metadata_flag_sizes p scr).1,E,rfl,a.tags⟩
theorem metadata_static_sizes :
    (SS).sockets.port.length=Fintype.card (a.z.2.key.Cells×a.z.2.key.Nodes) ∧
    (SS).sockets.closed.length=Fintype.card a.z.2.key.Cells ∧
    (SS).rulers.length=Fintype.card a.z.2.key.Cells :=by
  have len {T U:Type} [Fintype T] (f:T→U):(hostRows f).length=Fintype.card T:=by
    simp only [hostRows,List.length_map,Finset.length_toList,Finset.card_univ]
  exact ⟨len _,len _,len _⟩
theorem metadata_forest_sizes :
    (SS).source.length≤a.inputBound ∧ ∀x y,ForestRead.read (SS).source x y≤a.inputBound :=
  ⟨a.trueCap.srcLen,a.trueCap.srcRead⟩
#print axioms metadata_flag_sizes
#print axioms metadata_live_sizes
#print axioms metadata_static_sizes
#print axioms metadata_forest_sizes
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
