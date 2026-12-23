import KiwiLean.R412.SearchStaticAcceptedBounds
import KiwiLean.R412.SearchStaticMatrixPrice
import KiwiLean.R412.SearchStaticExpenseGrowth

/-! ## SearchStaticPriceCases -/
section
/-! Package dependent source rows for a uniform worst-case bit bound. The
size function is the number of source vertices, never the number of
auxiliary objects. All witnesses below are erased correctness facts for a
specific row; no winner, feasible LP point or supplied work bound occurs. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork Spread
structure PriceCase (h k:ℕ) where
  n:ℕ
  o:Fin n
  rows:Cells n
  z:SerialCell h (Fin n)
  t:TagTable z.2.key n
  base:z.2.key.Palette
  w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val
  colour:∀x,(readTagAt z.2.key t base x).1=w.tag x
  caps:w.GroundCaps (readNameCounts rows o z w t base colour) ((n+2)^k)
  hits:List (SerialHit h (Fin n))
  G:SimpleGraph (Fin n)
  graph:Represents (edgeVal (rowEdge rows)) G
  conn:G.Connected
  two:2≤n
  cells:rows.length≤n^2
  row:z∈(storedSerial h (List.finRange n)).1
  tags:t.length≤n+4*h
  trees:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z
namespace PriceCase
variable {h k:ℕ} (a:PriceCase h k)
abbrev d:=(a.n+2)^k
abbrev q:=readNameCounts a.rows a.o a.z a.w a.t a.base a.colour
abbrev cache:=a.w.groundCache a.q a.d a.caps
abbrev col:=a.w.produceColumns a.q a.d a.caps a.cache
abbrev visits:=a.w.produceRows a.q a.d a.caps a.cache a.col
abbrev desk:=actualDesk a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps a.hits
abbrev p:=a.desk.1.ports a.w a.o
abbrev st:=a.w.write a.z.2.key.standardWords a.o
abbrev m:=a.cache.points.1.length
abbrev denSeeds:=baseSeeds h a.z.2.key.level.val a.m a.z.1.val a.p.labels.length
abbrev scales:=scaleBank (directions h) a.m
abbrev inputBound:=sourceObsCap h a.n a.d
abbrev srcSize (h k:ℕ) (u:PriceCase h k):=u.n
abbrev charge:=acceptedLP a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps a.hits
theorem truePorts : Truth a.p a.st :=
  physical_sparse_truth a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps a.hits a.G a.graph a.conn a.two a.trees
theorem trueCap : Shape.PreparedRow.InputBounds a.w a.desk.1 a.inputBound :=
  real_observer_inputs a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps a.hits a.cells a.row a.tags a.G a.graph a.conn a.two a.trees
theorem obsCaps : Caps a.p (Shape.PreparedRow.observerToll a.inputBound) := a.w.observer_caps _ a.o _ a.trueCap
theorem size_m : a.m=Shape.PreparedRow.count (b:=a.z.2.key) (X:=Fin a.n) := by
  change a.cache.points.1.length=_;rw [a.cache.point_eq,(points_unique _ _ (List.nodup_finRange _)).dedup]
  exact listing_size _ (a.z.2.key.points_complete List.mem_finRange) (points_unique _ _ (List.nodup_finRange _))
private theorem left_card (n:ℕ) (Y:Type) [Fintype Y] : n≤Fintype.card (Fin n⊕Y) := by
  simp only [Fintype.card_sum,Fintype.card_fin];exact Nat.le_add_right n _
theorem sizes : a.n≤a.m ∧ a.m≤a.n+4*h := by
  rw [a.size_m]
  constructor
  · exact left_card a.n a.z.2.key.Nodes
  · simpa only [Fintype.card_fin] using augmented_size a.z.2.key (Fin a.n)
theorem exponent_distortion : a.z.1.val≤4*a.n:=by
  have P:=a.z.1.isLt;change _<4*Fintype.card (Fin a.n)+1 at P;simpa only [Fintype.card_fin] using Nat.le_of_lt_succ P
theorem all_base_seeds (h:ℕ) : ∃k,∀ (b:Shape h) (m D L:ℕ),
    let s:=baseSeeds h b.level.val m D L;s.1.K.length+s.1.den.length+s.1.len.length+s.2≤(m+D+L+2)^k := by
  classical
  choose f H using fun b:Shape h=>baseSeeds_growth h b.level.val
  refine ⟨Finset.univ.sup f,fun b m D L=>(H b m D L).trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ b)))⟩
#print axioms sizes
#print axioms obsCaps
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end


/-! ## SearchStaticPriceGrowth -/
section
/-! Genuine common storage and observation capacities as ordinary
polynomials in the source vertex count, uniformly on all prepared rows. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork Spread
variable {h k:ℕ}
abbrev Grow (f:PriceCase h k→ℕ):=VisitGrowth (srcSize h k) f
abbrev growthOf {f:PriceCase h k→ℕ} (v:Grow f):Growing (srcSize h k):=⟨f,v⟩
theorem growN : Grow (h:=h) (k:=k) (fun a=>a.n):=VisitGrowth.self _
theorem growD : Grow (h:=h) (k:=k) (fun a=>a.d):=by
  exact ((growthOf (@growN h k)+2)^k).bound
theorem growM : Grow (h:=h) (k:=k) (fun a=>a.m):=by
  have P:Grow (fun a:PriceCase h k=>a.n+4*h):=growN.add (VisitGrowth.const _)
  exact P.mono fun a=>a.sizes.2
theorem growInput : Grow (h:=h) (k:=k) (fun a=>a.inputBound):=sourceObs_growth h _ _ growN growD
theorem growObs : Grow (h:=h) (k:=k) (fun a=>Shape.PreparedRow.observerToll a.inputBound):=observer_growth _ growInput
theorem growGround :
    Grow (fun a:PriceCase h k=>nameLoad a.cache.points) ∧ Grow (fun a:PriceCase h k=>nameLoad a.cache.labels) ∧
    Grow (fun a:PriceCase h k=>nameLoad a.cache.edges) ∧ Grow (fun a:PriceCase h k=>nameLoad a.cache.rays) := by
  have Z:Grow (fun a:PriceCase h k=>nameBound (nameBound a.d 40) 8):=by
    let d:=growthOf (@growD h k)
    exact (((d+16)^40+16)^8).bound
  exact ⟨Z.mono (fun a=>a.cache.point_size),Z.mono (fun a=>a.cache.label_size),Z.mono (fun a=>a.cache.edge_size),Z.mono (fun a=>a.cache.ray_size)⟩
private theorem growBound {f:PriceCase h k→ℕ} (H:Grow f) (j:ℕ) : Grow (fun a=>nameBound (f a) j) :=
  (H.add (VisitGrowth.const 16)).pow j
theorem growNames : Grow (fun a:PriceCase h k=>nameLoad a.col.seq) ∧ Grow (fun a:PriceCase h k=>nameLoad a.visits.seq) := by
  have B:Grow (fun a:PriceCase h k=>nameBound a.d 40):=growBound growD 40
  have P:Grow (fun a:PriceCase h k=>nameBound (nameBound a.d 40) 4096):=growBound B 4096
  have C:Grow (fun a:PriceCase h k=>nameLoad a.col.seq):=
    P.mono (fun a=>(a.w.physical_schema_bill a.q a.d a.caps).1)
  have L:Grow (fun a:PriceCase h k=>a.col.seq.1.length):=C.mono (fun a=>Nat.le_add_right a.col.seq.1.length a.col.seq.2)
  have V:Grow (fun a:PriceCase h k=>nameBound a.d 40+a.col.seq.1.length+2):=(B.add L).add (VisitGrowth.const 2)
  have I:Grow (fun a:PriceCase h k=>nameBound (nameBound a.d 40+a.col.seq.1.length+2) 4096):=growBound V 4096
  exact ⟨C,I.mono (fun a=>(a.w.physical_schema_bill a.q a.d a.caps).2)⟩
theorem growLabelCount : Grow (fun a:PriceCase h k=>a.p.labels.length):=growObs.mono (fun a=>a.obsCaps.labels)
theorem growSeeds : Grow (fun a:PriceCase h k=>a.denSeeds.1.K.length+a.denSeeds.1.den.length+a.denSeeds.1.len.length+a.denSeeds.2) := by
  obtain ⟨j,J⟩:=all_base_seeds h
  have a:=@growM h k;have b:=@growLabelCount h k
  have d:Grow (fun a:PriceCase h k=>a.z.1.val):=((VisitGrowth.const 4).mul growN).mono (fun a=>a.exponent_distortion)
  have H:Grow (fun a:PriceCase h k=>(a.m+a.z.1.val+a.p.labels.length+2)^j):=
    ((growthOf a+growthOf d+growthOf b+2)^j).bound
  exact H.mono (fun a=>J a.z.2.key _ _ _)
def scalePower (h:ℕ) := max (Classical.choose (scaleLookup_budget (directions h))) (Classical.choose (scaleBank_budget (directions h)))
def scaleBound (a:PriceCase h k) := (a.m+2)^scalePower h
theorem growScales : Grow (fun a:PriceCase h k=>a.scaleBound):=by
  exact ((growthOf (@growM h k)+2)^(scalePower h)).bound
theorem scales_small (a:PriceCase h k) :
    a.scales.2≤a.scaleBound ∧ ∀j,(scaleRead a.scales.1 j).1.length+(scaleRead a.scales.1 j).2≤a.scaleBound := by
  have pos:0<a.m:=(show 0<a.n by have X:=a.two;omega).trans_le a.sizes.1
  have P:=Classical.choose_spec (scaleBank_budget (directions h)) a.m pos
  have Q:=Classical.choose_spec (scaleLookup_budget (directions h)) a.m pos
  exact ⟨(Nat.le_add_left ..).trans (P.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))),
    fun j=>(Q j).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))⟩
#print axioms growNames
#print axioms growSeeds
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
