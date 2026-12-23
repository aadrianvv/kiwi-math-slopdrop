import KiwiLean.R412.SearchMetadataExpectedPage
import KiwiLean.R412.SearchMetadataHeaderBinding
import KiwiLean.R412.SearchMetadataImageGround
import KiwiLean.R412.SearchMetadataOrdinalPage
/-! An equality of whole pages fixes the dependent header types for
clock and test-slot adapters, rather than asking the runtime for
separate equalities, casts, cardinality witnesses or a new ordering. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => a.w.toCode p scr a.o List.mem_finRange
def originalPage : PageMeta H a.z scr:=
  {(a.expectedPage H scr p) with head:=⟨(C).j,(C).l,(C).w,(C).N,(C).bits⟩}
theorem expected_original : a.expectedPage H scr p=a.originalPage p scr := by
  let v:=a.expectedPage H scr p
  let orig:Headers:=⟨(C).j,(C).l,(C).w,(C).N,(C).bits⟩
  have P:=a.preflightHead_actual p scr
  have eq (s t:Headers) (E:s.j=t.j ∧ s.l=t.l ∧ s.w=t.w ∧ s.N=t.N ∧ s.bits=t.bits):s=t:=by
    rcases E with ⟨j,l,w,n,b⟩;cases s;cases t;congr
  exact congrArg (fun u:Headers=>{v with head:=u}) (eq v.head orig P)
local notation "v" => a.originalPage p scr
local notation "d" => ((v).img.ordinals (v).keys).1
theorem original_list_data :
    (C).scales.vertices=(d).xs.data ∧ (v).tile.edges=(C).print.edges ∧
    (v).tile.picks=(C).print.picks ∧ (C).print.size=a.n ∧ (C).chart.extras=Fintype.card a.z.2.key.Nodes ∧
    (v).img.guards.aux.toFinset=(C).aux ∧ (v).img.guards.aux.Nodup :=
  snapshot_core_lists a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
theorem original_plan_data (e:(d).es.Id) (x y:(d).xs.Id):
    (planPort (d).xs (d).es (v).img.width (v).img.sockets e x).1
      =(C).print.port ((d).es.equiv e) ((d).xs.equiv x) ∧
    (planDist (d).xs (v).img.width (v).img.source x y).1=(C).print.d ((d).xs.equiv x) ((d).xs.equiv y) :=
  snapshot_plan_reads a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
    a.G a.graph a.conn a.two a.trees (d).xs (d).es e x y
theorem original_constant_data :
    (v).img.bRat.read=(C).scales.b ∧ (v).img.delta.read=(C).chart.Δ ∧ (v).img.K.read=(C).scales.K := by
  have P:=snapshot_scalars a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
    a.G a.graph a.conn a.two a.trees
  exact ⟨P.2.2.1,P.2.2.2.2.1,P.2.1⟩
#print axioms expected_original
#print axioms original_list_data
#print axioms original_plan_data
#print axioms original_constant_data
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
