import KiwiLean.R412.SearchTapePhysicalCartRates
import KiwiLean.R412.SearchTapePriceRowWidth
import KiwiLean.R412.SearchTapeTrueSystem
import KiwiLean.R412.SearchTapePageGameCost
import KiwiLean.R412.SearchTapeSurvivingOutput

/-! A physical LP row, clock scripts and the actual coin addresses.
No postulated selector, solver, bounded feasible point or admissible
separation row is needed. Also covers every unsuccessful guard branch. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "m" => a.w.numCols
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "M" => (4096*(C).j)
local notation "A" => cutBound N (Fintype.card X)
local notation "K" => (Classical.choose minCost_power)
local notation "cart" => a.publishedCart p scr M
theorem physical_gate_cost (rows:List RawLine) (actual:linesView rows=namedView (C).problem (C).order)
    (cap rwid:ℕ) (nz:1≤rwid) (fits:∀v∈rows,v.cells.length≤cap ∧ v.Fits rwid)
    (sh:SupplySheet X a.z.2.key.Cells (outer m A) M N (C).l (C).steps (2*((C).l+4))) (u:(C).Tape)
    (U:∀j i z slot ek x,value (sh.clockWord (cart).eq (j,i,some z,slot,ek,x)).1=(((u.1 j) i).1 z slot ek x).val)
    (V:∀j i slot ek x,value (sh.clockWord (cart).eq (j,i,none,slot,ek,x)).1=(((u.1 j) i).2 slot ek x).val):
    let s:=a.lpWidth rows.length
    let r:=a.cartRate N M s
    let trial:=(cart).attempt (C).positive (C).bits A rows sh
    trial.2≤pageGameBill (cart).xs.length (cart).names.length m rows.length cap rwid (C).bits A M N (C).steps sh.clock.length K r r ∧
    ∀q,trial.1=some (some q)→q.1.ok ∧ (C).problem.feasible q.1.point ∧
      Coeffs q.1 s ∧ ProducedBy (fun v j=>(cart).play (C).positive sh v j) q:=by
  intro s r trial
  obtain ⟨box,short,cover,dim⟩:=a.true_system p scr
  obtain ⟨same,table⟩:=physical_names (C).problem (C).order rows actual
  let P:=occSystem (C).problem (C).order same
  have region:=occ_region (C).problem (C).order same cover
  have bx:P.box:=fun y good=>box y ((region.point y).mpr good)
  have bd:P.bits (C).bits:=fun j=>short _
  have lt0:0<A:=by unfold cutBound;omega
  have Z:=(cart).attempt_limits (C).positive (C).scales (a.publishedCart_topology p scr M) (C).bits A K rows P table
    bx bd dim lt0 rfl cap rwid nz fits (Classical.choose_spec minCost_power) sh u.1 U V r r
    (fun v ok _ bounds=>a.true_cart_rates p scr M s v ok bounds)
  refine ⟨Z.1,?_⟩
  intro q hq;obtain ⟨ok,feas,width,tr⟩:=Z.2 q hq
  exact ⟨ok,(region.point q.1.point).mpr feas,width,tr⟩

/-- Get the actual previous distance table on the very same optimizer
point. No user-supplied bound on the table, its denominators, or an ideal
LP trajectory. The label count is the actual materialized label bank. -/
theorem physical_kept_table (rows:ℕ)
    (sh:SupplySheet X a.z.2.key.Cells (outer m A) M N (C).l (C).steps (2*((C).l+4))) (u:(C).Tape)
    (U:∀j i z slot ek x,value (sh.clockWord (cart).eq (j,i,some z,slot,ek,x)).1=(((u.1 j) i).1 z slot ek x).val)
    (V:∀j i slot ek x,value (sh.clockWord (cart).eq (j,i,none,slot,ek,x)).1=(((u.1 j) i).2 slot ek x).val)
    (v:TapeRow m) (st:TapeStage X M) (ok:v.ok) (sz:Coeffs v (a.lpWidth rows))
    (live:ProducedBy (fun y j=>(cart).play (C).positive sh y j) (v,some st)):
    let s:=a.lpWidth rows;let r:=a.cartRate N M s
    st.Canonical ∧ ∀x y,(⟨Kit.metricBits (cart).xs.length M N m (cart).names.length (r+s+1)+1,
      oldLookup (cart).xs.length r⟩:QueryCap).Holds (pageRead (cart).eq st.costs x y):=by
  intro s r
  let Q:=(C).scales.kit M v.point;have H:=a.publishedCart_rows p scr M v ok
  have R:=a.true_cart_rates p scr M s v ok sz
  have B:=(cart).inputBits_of_rates v Q H r r s R sz
  have T:=(cart).kept_costs (C).positive v Q H ok B sh u.1 U V st live r R.eq
  have names:(cart).names.toFinset=Q.labels.labels:=by ext i;simpa only [List.mem_toFinset] using H.names i
  have num:Q.labels.labels.card=(cart).names.length:=names ▸ List.toFinset_card_of_nodup H.nameOnce
  refine ⟨T.2.1,?_⟩
  intro x y
  have z:=T.2.2 x y;rw [num] at z
  exact ⟨(T.2.1.read (cart).eq x y).1,z⟩
#print axioms physical_gate_cost
#print axioms physical_kept_table
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
