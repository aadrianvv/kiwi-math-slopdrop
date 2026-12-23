import KiwiLean.R412.SearchMetadataPageDims
import KiwiLean.R412.SearchMetadataClockColumnTransfer
/-! Global clock links recovered directly from a printed graph-free page.
Both natural indices are genuinely clipped by the stored depth; no
uniformity caveat is needed at an out-of-range query. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
namespace PriceCase
open Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
variable [Nonempty a.z.2.key.Cells]
local notation "T" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
theorem published_clock (j i:ℕ) (u x y:a.z.2.key.Points (X:=Fin a.n)):
    ((S).keyedBase K j x y).1.val=((T).coor.base j x y).val ∧
    ((S).keyedExtra K j i u x y).1.val=((T).coor.extra j i u x y).val := by
  let dims:=a.pageDims p scr
  let N:=Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
  let c:a.w.Column:=.inl (.inl (.inl (Snapshot.clockIndex N j,x,y)))
  let d:a.w.Column:=.inl (.inl (.inr (Snapshot.clockIndex N j,Snapshot.clockIndex N i,u,x,y)))
  have P:=(S).clockColsCast K dims.1 dims.2.2 j i u x y
  exact ⟨P.1.trans (sem_column a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits c),
    P.2.trans (sem_column a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits d)⟩
omit [Nonempty a.z.2.key.Cells] in
theorem published_clock_cost (j i:ℕ) (u x y:a.z.2.key.Points (X:=Fin a.n)):
    let f:=1+(S).col.length*((S).width+4)+3
    ((S).keyedBase K j x y).2≤(3*(S).degreeMax+6)+f+3 ∧
    ((S).keyedExtra K j i u x y).2≤(3*(S).degreeMax+6)+(3*(S).degreeMax+6)+f+4 := by
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (clamp_exact _ _).2 ((S).keyed_fee K _)) _,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (clamp_exact _ j).2 (clamp_exact _ i).2) ((S).keyed_fee K _)) _⟩
#print axioms published_clock
#print axioms published_clock_cost
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
