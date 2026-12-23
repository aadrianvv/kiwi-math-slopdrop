import KiwiLean.R412.SearchMetadataFaceBinding
/-! Global clock links recovered directly from a printed graph-free page.
Both natural indices are genuinely clipped by the stored depth; no
uniformity caveat is needed at an out-of-range query. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
private theorem clock_cast {X I E:Type} {r r':E→ℕ} {N N':ℕ} (R:r=r') (U:N=N') (j i:Fin (N+1)) (z x y:X):
    cast (congrArg₂ (RawMatrix.Columns X I) R U) (.inl (.inl (.inl (j,x,y))):RawMatrix.Columns X I r N)=
      (.inl (.inl (.inl (j.cast (congrArg (·+1) U),x,y)))) ∧
    cast (congrArg₂ (RawMatrix.Columns X I) R U) (.inl (.inl (.inr (j,i,z,x,y))):RawMatrix.Columns X I r N)=
      (.inl (.inl (.inr (j.cast (congrArg (·+1) U),i.cast (congrArg (·+1) U),z,x,y)))) := by
  cases R;cases U;exact ⟨rfl,rfl⟩
namespace PriceCase
open Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
variable [Nonempty a.z.2.key.Cells]
local notation "T" => (a.w.toCode p scr a.o List.mem_finRange).scales
theorem published_clock (j i:ℕ) (u x y:a.z.2.key.Points (X:=Fin a.n)):
    ((S).keyedBase K j x y).1.val=((T).coor.base j x y).val ∧
    ((S).keyedExtra K j i u x y).1.val=((T).coor.extra j i u x y).val := by
  let Z:=a.pageDims p scr;let N:=Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
  let c:=fun j=>(clamp (S).degreeMax j).1
  let f:=fun j=>(c j).cast (congrArg (·+1) Z.1)
  have F (j:ℕ): f j=⟨min j N,Nat.lt_succ_of_le (min_le_right ..)⟩:=by
    apply Fin.ext;change (clamp (S).degreeMax j).1.val=min j N;rw [(clamp_exact ..).1,Z.1]
  have C (j:ℕ): (f j).cast (congrArg (·+1) Z.1.symm)=c j:=Fin.ext rfl
  have B:=clock_cast (I:=a.w.Label) Z.2.2.symm Z.1.symm (f j) (f i) u x y
  rw [C j,C i] at B
  constructor
  · change ((S).keyedColumn K (.inl (.inl (.inl (c j,x,y))))).1.val=_
    rw [←B.1,sem_column]
    rw [F j];rfl
  · change ((S).keyedColumn K (.inl (.inl (.inr (c j,c i,u,x,y))))).1.val=_
    rw [←B.2,sem_column]
    rw [F j,F i];rfl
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
