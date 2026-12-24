import KiwiLean.S0047.EnlargedColumnLoads
/-! Read the integral Hall allocation on its physical columns. A new
leading slot is the parity-designated column and receives no regular color. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

def bitsOf {w d:ℕ} (H:Fin w→Finset (Fin d)) (c:ℕ):Fin (w+1)→ℕ:=
  Fin.cases 0 fun j=>if p:c<d then (if (⟨c,p⟩:Fin d)∈H j then 1 else 0) else 0

@[simp] lemma bits_zero {w d:ℕ} (H:Fin w→Finset (Fin d)) (c:ℕ): bitsOf H c 0=0:=rfl

lemma bits_bound {w d:ℕ} (H:Fin w→Finset (Fin d)) (c:ℕ) (j:Fin (w+1)):
    bitsOf H c j≤1:=by
  refine Fin.cases (by rw [bits_zero];decide) (fun i=>?_) j
  simp only [bitsOf,Fin.cases_succ];split_ifs <;>omega

lemma bits_mass {w d:ℕ} (H:Fin w→Finset (Fin d)) (c:Fin d):
    (∑j,bitsOf H c j)=(univ.filter (fun j=>c∈H j)).card:=by
  rw [Fin.sum_univ_succ,bits_zero,Nat.zero_add,Finset.card_filter]
  apply Finset.sum_congr rfl;intro j _
  change (if h:c.val<d then if (⟨c.val,h⟩:Fin d)∈H j then 1 else 0 else 0)=_
  rw [dite_eq_left c.isLt]

lemma bits_total_zero {w d:ℕ} (H:Fin w→Finset (Fin d)):
    blockLoad (bitsOf H) 0 d 0=0:=by simp [blockLoad]

lemma bits_total_succ {w d:ℕ} (H:Fin w→Finset (Fin d)) (j:Fin w):
    blockLoad (bitsOf H) 0 d j.succ=(H j).card:=by
  simp only [blockLoad,Nat.zero_add,←Fin.sum_univ_eq_sum_range]
  simp only [bitsOf,Fin.cases_succ,dite_eq_left (Fin.isLt _),Fin.eta]
  rw [←Finset.card_filter]
  simp

def addedReserve (i:ℕ) : ℕ:=if i=0 then 3 else if i=1 then 2 else 0

def bottomReal {d:ℕ} (z o:ℕ) (L:List (ℕ×ℕ)) (H:Fin L.length→Finset (Fin d)): Fin (L.length+1)→ℕ :=
  Fin.cases (z-o) fun j=>ShortTail.Greedy.residual L j-(H j).card+addedReserve j.val+(L.get j).2

def targetReal (z:ℕ) (L:List (ℕ×ℕ)):Fin (L.length+1)→ℕ:=
  Fin.cases z fun j=>(L.get j).1+addedReserve j.val

theorem loads_partition {d z r:ℕ} (L:List (ℕ×ℕ)) (H:Fin L.length→Finset (Fin d))
    (ez:r%2≤z) (cap:∀j,(H j).card≤ShortTail.Greedy.residual L j)
    (allows:∀j:Fin L.length,(L.get j).2≤(L.get j).1):
    (fun j=>bottomReal z (r%2) L H j+blockLoad (bitsOf H) 0 d j+(if j=0 then r%2 else 0))=targetReal z L:=by
  funext j
  refine Fin.cases ?_ (fun u=>?_) j
  · rw [bits_total_zero];simp only [bottomReal,targetReal,Fin.cases_zero,ite_true,Nat.add_zero];omega
  · rw [bits_total_succ];simp only [bottomReal,targetReal,Fin.cases_succ,ite_eq_right (Fin.succ_ne_zero u),Nat.add_zero]
    have A:=cap u;have B:=allows u;unfold ShortTail.Greedy.residual at *;omega
#print axioms loads_partition
#print axioms bits_mass
end
end KiwiLean.S0047.ColumnLR
