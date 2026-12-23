import KiwiLean.R412.SearchTapePageGameCost

/-! No caller supplies the width or dimensions of a retained clock or
a made-up successful sample. Recover a real internal sample on the
accepted LP point, then apply its guarded common-denominator invariant. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact PrivateGrid Adaptive Adaptive.ExactLP
variable {X I E:Type} [Fintype X] [DecidableEq X] {m N M A l T t b:ℕ}

theorem ClockCart.kept_costs (p:ClockCart X I m) (hm:0<M) (v:TapeRow m) (Q:Kit X I M N m)
    (H:p.Reads v Q) (ok:v.ok) (QB:Q.InputBits b) (sh:SupplySheet X E (outer m A) M N l T t)
    (coins:Fin (outer m A)→Kit.Script X M N T)
    (U:∀j i a z d x,value (sh.clockWord p.eq (j,i,some a,z,d,x)).1=(((coins j) i).1 a z d x).val)
    (V:∀j i z d x,value (sh.clockWord p.eq (j,i,none,z,d,x)).1=(((coins j) i).2 z d x).val)
    (s:TapeStage X M) (live:ProducedBy (fun y j=>p.play hm sh y j) (v,some s))
    (k:ℕ) (E:∀x y,(p.eq x y).2≤k):
    s.Dim p.xs.length (N+1) ∧ s.Canonical ∧ ∀x y,
      (pageRead p.eq s.costs x y).1.width≤Kit.metricBits p.xs.length M N m Q.labels.labels.card b+1 ∧
      (pageRead p.eq s.costs x y).2≤oldLookup p.xs.length k:=by
  obtain ⟨j,run⟩:=live s rfl
  change (p.play hm sh v j).1=some (some s) at run
  let make:=p.slide hm sh v j
  have dim:=p.seen hm sh v j s run
  have can:=clockHistory_canonical hm p.root make (N+1) id s run
  have F (h:ℕ) (hn:h<N+1) (u:Fin h→Fin (N+1)) (z:TapeStage X M)
      (live':(clockHistory hm p.root make h u).1=some (some z)) (a:Fin (N+1)):
      let L:=make z h a;L.eq=p.eq ∧ L.tag=p.tag M ∧ L.Fields Q hm z h (coins j a):=
    ⟨rfl,rfl,H.fields hm sh ok j a z (clockHistory_canonical hm p.root make h u z live') h
      (Nat.le_of_lt_succ hn) _ (U j a) (V j a)⟩
  have bits:=clockHistory_bits Q QB hm p.root p.eq (p.tag M) make (coins j) (N+1) le_rfl id s run F
  have xlen:p.xs.length=Fintype.card X:=(congrArg List.length H.xs).trans H.card
  refine ⟨dim,can,?_⟩
  intro x y
  have C:=(can.read p.eq x y).2 _ (bits.1 x y).within
  rw [←xlen] at C
  exact ⟨C,(pageRead_cost p.eq k E s.costs x y).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ dim.2.2) 1)⟩

#print axioms ClockCart.kept_costs
end KiwiLean.R412.BitWork
