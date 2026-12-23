import KiwiLean.R412.SearchTapeGuardProjection
import KiwiLean.R412.GuardDecision
import KiwiLean.R412.SearchOracleEquivalence

/-! The exact physical gate is invariant under expansion to ordinal row
occurrences even when the LP is infeasible. Only a passing first decision
uses the lexicographic equality of the two optimization operators. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 80000
namespace KiwiLean.R412.Bump.Exact.RandomClock
open Adaptive Adaptive.ExactLP Clock.ExactClock PrivateGrid
variable {X I ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  {m M N T : ℕ}

def ordinalEngine (check:Bool) (solve:Point m→Point m) (d:Coordinates X m) (v:List X)
    (Q:Point m→Kit X I M N m) (x:X) (hm:0<M) (t:ℕ) (u:Tape X M N m t) :
    Guarded (Point m×Option (Stage X M)) :=
  unchargedGate check solve (fun y a=>inspect d v N y a.tower) (cutBound N (Fintype.card X))
    (fun y w=>(Q y).checked x hm w) (outer m (cutBound N (Fintype.card X))) u

private theorem counted_map (P:System ι m) (o:List ι) (cover:∀j,j∈o) (b:ℕ) :
    (fun y=>(countedOracle P o b y).1)=oracle P o b := by
  funext y
  exact (countedOracle_spec (c:=y) (o:=o) cover P b (input_short 0 y)).1

theorem readGuard (P:System ι m) (o:List ι) (cover:∀j,j∈o) (b:ℕ) (d:Coordinates X m) (v:List X)
    (Q:Point m→Kit X I M N m) (x:X) (hm:0<M) (u:Tape X M N m T) :
    (guarded P o b d v Q x hm T u).map (Option.map observeProgress)=
      ordinalEngine (decision P o b) (oracle P o b) d v Q x hm T u := by
  let c:=countedDecision P o b
  let K:=fullKernel P o b d v Q x hm T
  let test (y:Point m) (u:Kit.Script X M N T):=(Q y).checked x hm u
  let ins (y:Point m) (a:Stage X M):=inspect d v N y a.tower
  let A:=cutBound N (Fintype.card X)
  have V:=(chargedGate_view c K test u)
  have e : c.1=decision P o b := (countedDecision_spec cover P b).1
  have E := counted_map P o cover b
  have F:=unchargedGate_congr c.1 (decision P o b) (fun y=>(countedOracle P o b y).1) (oracle P o b)
    e (fun _=>E) ins A test (outer m A) u
  exact V.trans F

theorem readOrdinalGuard (P:System ι m) (o:List ι) (cover:∀j,j∈o) (b:ℕ)
    (box:P.box) (hb:P.bits b) (d:Coordinates X m) (v:List X)
    (Q:Point m→Kit X I M N m) (x:X) (hm:0<M) (u:Tape X M N m T) :
    let S:=ordinalRows P o
    let ids:=List.finRange o.length
    (guarded P o b d v Q x hm T u).map (Option.map observeProgress)=
      ordinalEngine (decision S ids b) (oracle S ids b) d v Q x hm T u := by
  intro S ids
  have R:=ordinal_region P o cover
  have F:(∃y,P.feasible y) ↔ (∃y,S.feasible y) := exists_congr R.point
  have B:S.box := fun y hy=>box y ((R.point y).mpr hy)
  have Z:S.bits b := fun i=>hb (o.get i)
  have A:decision P o b=true ↔ ∃y,P.feasible y := decision_spec (order:=o) cover box hb
  have D:decision S ids b=true ↔ ∃y,S.feasible y := decision_spec (order:=ids) List.mem_finRange B Z
  have eq:decision P o b=decision S ids b := Bool.eq_iff_iff.mpr (A.trans (F.trans D.symm))
  have sol (yes:decision P o b=true) : oracle P o b=oracle S ids b := by
    obtain ⟨y,hy⟩:=A.mp yes
    exact funext fun c=>(ordinal_oracle P o cover b box hb hy c).symm
  have E:=readGuard P o cover b d v Q x hm u
  exact E.trans (unchargedGate_congr (decision P o b) (decision S ids b) _ _ eq sol
    (fun y (a:Stage X M)=>inspect d v N y a.tower) (cutBound N (Fintype.card X))
    (fun y w=>(Q y).checked x hm w) (outer m (cutBound N (Fintype.card X))) u)

#print axioms readGuard
#print axioms readOrdinalGuard
end KiwiLean.R412.Bump.Exact.RandomClock
