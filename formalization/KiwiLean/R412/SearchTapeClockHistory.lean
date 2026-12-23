import KiwiLean.R412.SearchTapeClockStageJoin
import KiwiLean.R412.SearchTapeSplitDimensions

/-! Literal streaming history of the clock. Stored array size is counted
by induction on the executed branch. Its canonical rational width uses
the already proved common-grid theorem on that exact reached prefix, not
a bound obtained by iterating an arithmetic-width polynomial N times. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 200000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact PrivateGrid Adaptive
variable {X I A:Type} {M t N m:ℕ}

def TapeStage.Dim (p:TapeStage X M) (n h:ℕ) :=
  p.tree.layers.length=h ∧ p.tree.Dim n ∧ p.costs.length≤n*n
theorem init_stage_dim (x:X) (n:ℕ): (TapeStage.init (M:=M) x).Dim n 0:=⟨rfl,initDim ..,Nat.zero_le _⟩
theorem metricPage_count (xs:List X) (f:X→X→Fraction×ℕ) : (metricPage xs f).1.length=xs.length*xs.length := by
  simp [metricPage,tabKeys,gather_rows,List.length_product]

theorem LiveStep.next_dim (L:LiveStep X I M t) (hm:0<M) (p:TapeStage X M) (h:ℕ)
    (s:TapeStage X M) (hp:p.Dim L.xs.length h) (e:(L.execute hm p h).1=some (some s)) :
    s.Dim L.xs.length (h+1) := by
  unfold LiveStep.execute at e;dsimp only at e;split at e
  · split at e
    · contradiction
    rename_i xs H
    change (L.complete hm p h xs).1=some (some s) at e
    unfold LiveStep.complete at e;dsimp only at e;split at e
    · rcases Option.map_eq_some_iff.mp e with ⟨r,rr,v⟩
      have dims:=firstBatch_dim hm L.xs p.tree.root L.eq L.tag L.small.1 L.fresh _ r rr
      have target:=Option.some.inj v;subst s
      exact ⟨congrArg (·+1) hp.1,nextDim p.tree _ hp.2.1 h r dims.1 dims.2,(metricPage_count _ _).le⟩
    contradiction
  contradiction

def clockHistory (hm:0<M) (x:X) (make:TapeStage X M→ℕ→A→LiveStep X I M t) (k:ℕ) (u:Fin k→A) :=
  forwardCells (fun p h a=>(make p h a).execute hm p h) (TapeStage.init x) k u

theorem clockHistory_dim (hm:0<M) (x:X) (make:TapeStage X M→ℕ→A→LiveStep X I M t) (n:ℕ)
    (Xlen:∀p h a,(make p h a).xs.length=n) (k:ℕ) (u:Fin k→A) (s:TapeStage X M)
    (H:(clockHistory hm x make k u).1=some (some s)):s.Dim n k := by
  induction k generalizing s with
  | zero=>cases Option.some.inj (Option.some.inj H);exact init_stage_dim ..
  | succ k ih=>
    let f:=fun p h a=>(make p h a).execute hm p h;let rest:=fun i:Fin k=>u i.succ
    let r:=forwardCells f (TapeStage.init x) k rest
    cases z:r.1 with
    | none=>change (match r.1 with | none=>(none,r.2+2) | some none=>(some none,r.2+2) |
        some (some p)=>((f p k (u 0)).1,r.2+(f p k (u 0)).2+4)).1=some (some s) at H;rw [z] at H;contradiction
    | some v=>cases v with
      | none=>change (match r.1 with | none=>(none,r.2+2) | some none=>(some none,r.2+2) |
          some (some p)=>((f p k (u 0)).1,r.2+(f p k (u 0)).2+4)).1=some (some s) at H;rw [z] at H;contradiction
      | some p=>
        have D:=ih rest p z
        change (match r.1 with | none=>(none,r.2+2) | some none=>(some none,r.2+2) |
          some (some p)=>((f p k (u 0)).1,r.2+(f p k (u 0)).2+4)).1=some (some s) at H
        rw [z] at H
        have E:=(make p k (u 0)).next_dim hm p k s (Xlen p k (u 0) ▸ D) H
        rw [Xlen] at E;exact E

variable [Fintype X] [DecidableEq X]
theorem clockHistory_view (Q:Kit X I M N m) (hm:0<M) (x:X) (eq:X→X→Bool×ℕ)
    (tag:Fin M×X→Fin M×X→Bool×ℕ) (make:TapeStage X M→ℕ→A→LiveStep X I M t) (decode:A→Kit.Deal X M t)
    (k:ℕ) (u:Fin k→A)
    (F:∀h<k,∀v:Fin h→A,∀p,(clockHistory hm x make h v).1=some (some p)→∀a,
      let L:=make p h a;L.eq=eq ∧ L.tag=tag ∧ L.Fields Q hm p h (decode a)) :
    mapGuard (fun s:TapeStage X M=>s.mean hm eq tag) (clockHistory hm x make k u).1=
      Guarded.fold (Q.guarded hm) (Stage.start x hm) k (fun i=>decode (u i)) := by
  rw [←TapeStage.init_decode x hm eq tag]
  apply forwardCells_view
  intro j hj v p live a
  obtain ⟨E,T,C⟩:=F j hj v p live a
  have H:=C.execute_read;rw [E,T] at H;exact H

theorem clockHistory_bits (Q:Kit X I M N m) {b:ℕ} (B:Q.InputBits b) (hm:0<M) (x:X)
    (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ) (make:TapeStage X M→ℕ→A→LiveStep X I M t)
    (decode:A→Kit.Deal X M t) (k:ℕ) (kN:k≤N+1) (u:Fin k→A) (p:TapeStage X M)
    (live:(clockHistory hm x make k u).1=some (some p))
    (F:∀h<k,∀v:Fin h→A,∀s,(clockHistory hm x make h v).1=some (some s)→∀a,
      let L:=make s h a;L.eq=eq ∧ L.tag=tag ∧ L.Fields Q hm s h (decode a)) :
    (∀a c,Short (Kit.metricBits (Fintype.card X) M N m Q.labels.labels.card b) ((pageRead eq p.costs a c).1.read)) ∧
    (k≤N→∀c a z,Short (Kit.metricBits (Fintype.card X) M N m Q.labels.labels.card b) (Q.table (p.mean hm eq tag) k c a z)) := by
  have V:=clockHistory_view Q hm x eq tag make decode k u F
  rw [live] at V;exact B.guarded_words hm x k kN _ (p.mean hm eq tag) V.symm

#print axioms clockHistory_dim
#print axioms clockHistory_view
#print axioms clockHistory_bits
end KiwiLean.R412.BitWork
