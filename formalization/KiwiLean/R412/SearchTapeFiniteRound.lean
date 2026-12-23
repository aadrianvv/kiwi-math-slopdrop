import KiwiLean.R412.GuardTape

/-! A metered chronological traversal with exactly the original three
outcomes. Costs are bounded on genuine reached prefixes rather than all
hypothetical states or only states of the truthful geometric guess. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
namespace KiwiLean.R412.BitWork
open PrivateGrid
variable {α β σ τ:Type}

def forwardCells (f:σ→ℕ→α→Guarded σ×ℕ) (s:σ) : (n:ℕ)→(Fin n→α)→Guarded σ×ℕ
  | 0,_=>(some (some s),2)
  | n+1,w=>let h:=forwardCells f s n (fun i=>w i.succ)
            match h.1 with
            | none=>(none,h.2+2)
            | some none=>(some none,h.2+2)
            | some (some p)=>let v:=f p n (w 0);(v.1,h.2+v.2+4)

def mapGuard (r:σ→τ) (s:Guarded σ) : Guarded τ:=s.map (Option.map r)

theorem forwardCells_view (f:σ→ℕ→α→Guarded σ×ℕ) (s:σ) (g:τ→ℕ→β→Guarded τ) (dec:σ→τ) (bits:α→β)
    (n:ℕ) (w:Fin n→α)
    (S:∀j<n,∀v:Fin j→α,∀p,(forwardCells f s j v).1=some (some p) →
      ∀x,mapGuard dec (f p j x).1=g (dec p) j (bits x)) :
    mapGuard dec (forwardCells f s n w).1=Guarded.fold g (dec s) n (fun i=>bits (w i)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    let rest:=fun i:Fin n=>w i.succ
    have old:=ih rest (fun j hj=>S j (Nat.lt_succ_of_lt hj))
    change _=(Guarded.fold g (dec s) n (fun i=>bits (rest i))).bind (fun p=>Guarded.next g p n (bits (w 0)))
    rw [←old];cases H:(forwardCells f s n rest).1 with
    | none=>simp only [forwardCells,mapGuard,rest,H,Option.map_none,Option.bind_none]
    | some v=>cases v with
      | none=>simp [forwardCells,mapGuard,rest,H,Guarded.next]
      | some p=>
        have E:=S n (Nat.lt_succ_self _) rest p H (w 0)
        simpa [forwardCells,mapGuard,rest,H,Guarded.next] using E

theorem forwardCells_work (f:σ→ℕ→α→Guarded σ×ℕ) (s:σ) (n k:ℕ) (w:Fin n→α)
    (C:∀j<n,∀v:Fin j→α,∀p,(forwardCells f s j v).1=some (some p)→∀x,(f p j x).2≤k) :
    (forwardCells f s n w).2≤2+n*(k+4) := by
  induction n with
  | zero=>simp [forwardCells]
  | succ n ih=>
    let rest:=fun i:Fin n=>w i.succ
    have H:=ih rest (fun j hj=>C j (Nat.lt_succ_of_lt hj))
    let t:=forwardCells f s n rest
    change t.2≤2+n*(k+4) at H
    rw [Nat.succ_mul n (k+4)]
    cases q:t.1 with
    | none=>change (match t.1 with | none=>(none,t.2+2) | some none=>(some none,t.2+2) | some (some p)=>((f p n (w 0)).1,t.2+(f p n (w 0)).2+4)).2≤_;rw [q];dsimp only;omega
    | some v=>cases v with
      | none=>change (match t.1 with | none=>(none,t.2+2) | some none=>(some none,t.2+2) | some (some p)=>((f p n (w 0)).1,t.2+(f p n (w 0)).2+4)).2≤_;rw [q];dsimp only;omega
      | some p=>
        have D:=C n (Nat.lt_succ_self _) rest p q (w 0)
        change (match t.1 with | none=>(none,t.2+2) | some none=>(some none,t.2+2) | some (some p)=>((f p n (w 0)).1,t.2+(f p n (w 0)).2+4)).2≤_;rw [q];dsimp only;omega

#print axioms forwardCells_view
#print axioms forwardCells_work
end KiwiLean.R412.BitWork
