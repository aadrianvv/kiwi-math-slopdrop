import KiwiLean.R412.SearchPrintedLPGate
import KiwiLean.R412.SearchTapeOracle

/-! A fully metered LP on the physical signed-number records. The failed
decision never invokes optimization. On success it returns exactly the
lexicographic optimizer of the emitted (possibly repeated) constraints.
Nothing in the operation bound assumes feasibility of a false guess. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m : ℕ}

def printedOptimize (s : ℕ) (ps : List RawLine) (c : TapeRow m) :=
  let a:=admitRows m ps;let v:=binaryGate a.1 s
  if v.1 then let z:=oracleWords a.1 s c
              (some z.1,a.2+v.2+z.2+4)
  else (none,a.2+v.2+2)

def printedBill (m r l raw s w K : ℕ) :=
  admitBill m r l raw+digitalBill m r r s (2*(r+m+1)+5)+oracleBill m r r s w K+4

theorem printedOptimize_exec (ps : List RawLine) (P : System (Fin ps.length) m) (c : TapeRow m)
    (s l raw w K : ℕ) (power : ∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (D : HoldsLineDeck ps P) (B : P.bits s) (box : P.box)
    (W : 1≤raw) (F : ∀z∈ps,z.cells.length≤l ∧ z.Fits raw)
    (co : c.ok) (cw : ∀j,Short w (c.point j)) :
    let v:=printedOptimize s ps c
    (v.1.isSome=true ↔ ∃x,P.feasible x) ∧
      (∀y,v.1=some y → y.ok ∧ y.point=ExactLP.oracle P (List.finRange ps.length) s c.point) ∧
      v.2≤printedBill m ps.length l raw s w K := by
  intro v
  let a:=admitRows m ps;let g:=binaryGate a.1 s
  obtain ⟨O,Y⟩:=admitRows_present ps P D
  have I : a.1.map Prod.fst=List.finRange ps.length := admitRows_names ps
  have L : a.1.length=ps.length := by simpa using congrArg List.length I
  have all (i : Fin ps.length) : i∈a.1.map Prod.fst := I ▸ List.mem_finRange i
  have G:=finiteGate_correct P a.1 O Y all s B box
  have A : a.2≤admitBill m ps.length l raw := admitRows_fee ps l raw W F
  have V : g.2≤digitalBill m ps.length ps.length s (2*(ps.length+m+1)+5) := L ▸ G.2
  by_cases p:g.1=true
  · have feas:=G.1.mp p
    have y:=oracleWords_read P a.1 c s O Y co
    rw [I] at y
    have t:=oracleWords_work P a.1 c s w K O Y co all box B feas cw power
    rw [L] at t
    dsimp only [v,printedOptimize]
    rw [ite_eq_left p]
    exact ⟨⟨fun _=>feas,fun _=>rfl⟩,fun y' e=>Option.some.inj e ▸ y,
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add A V) t) 4⟩
  have nf : ¬∃x,P.feasible x := mt G.1.mpr p
  dsimp only [v,printedOptimize]; rw [ite_eq_right p]
  refine ⟨by simp [nf],by simp,?_⟩
  change a.2+g.2+2≤_;unfold printedBill;omega

theorem printedBill_growth {α : Type} {v m r l raw s w : α→ℕ} (K : ℕ)
    (M : Growth v m) (R : Growth v r) (L : Growth v l) (A : Growth v raw)
    (S : Growth v s) (W : Growth v w) :
    Growth v (fun i=>printedBill (m i) (r i) (l i) (raw i) (s i) (w i) K) := by
  unfold printedBill admitBill deckCap lineCap invBill
  repeat' first | assumption | apply oracleCost_growth | apply digitalCost_polynomial |
    apply Growth.const | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem printedOptimize_polynomial :
    ∃k : ℕ,∀ {m : ℕ} (ps : List RawLine) (P : System (Fin ps.length) m) (c : TapeRow m)
    (s l raw w : ℕ) (_ : HoldsLineDeck ps P) (_ : P.bits s) (_ : P.box)
    (_ : 1≤raw) (_ : ∀z∈ps,z.cells.length≤l ∧ z.Fits raw) (_ : c.ok) (_ : ∀j,Short w (c.point j)),
    (printedOptimize s ps c).2≤(m+ps.length+l+raw+s+w+2)^k := by
  obtain ⟨K,PK⟩:=minCost_power
  let v (x : ℕ×ℕ×ℕ×ℕ×ℕ×ℕ):=x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2
  have G := printedBill_growth (v:=v) (m:=fun x=>x.1) (r:=fun x=>x.2.1)
    (l:=fun x=>x.2.2.1) (raw:=fun x=>x.2.2.2.1) (s:=fun x=>x.2.2.2.2.1) (w:=fun x=>x.2.2.2.2.2) K
  obtain ⟨k,B⟩:=G (Growth.small (by intro x;dsimp [v];omega)) (Growth.small (by intro x;dsimp [v];omega))
    (Growth.small (by intro x;dsimp [v];omega)) (Growth.small (by intro x;dsimp [v];omega))
    (Growth.small (by intro x;dsimp [v];omega)) (Growth.small (by intro x;dsimp [v];omega))
  refine ⟨k,?_⟩;intro m ps P c s l raw w D Z box W F co cw
  exact (printedOptimize_exec ps P c s l raw w K PK D Z box W F co cw).2.2.trans (B (m,ps.length,l,raw,s,w))

#print axioms printedOptimize_exec
#print axioms printedOptimize_polynomial
end KiwiLean.R412.BitWork
