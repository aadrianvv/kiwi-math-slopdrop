import KiwiLean.R412.SearchTerminalPhysicalLane
import KiwiLean.R412.SearchTerminalNameCost

/-! Complexity of the literal occupied-bin pipeline. Every dynamic
word read is charged, and the number of sorted/grouped items is bounded
by the number of input rows, not their numerical coordinates. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing
variable {n : ℕ}

theorem filterRows_work (onEdge : Fin n→Bool×ℕ) (rows : List (Fin n)) (K : ℕ)
    (h : ∀ x,(onEdge x).2≤K) :
    (filterRows onEdge rows).1.length≤rows.length ∧ (filterRows onEdge rows).2≤1+rows.length*(K+3) := by
  induction rows with
  | nil=>simp [filterRows]
  | cons x xs ih=>
    have H:=h x
    unfold filterRows
    dsimp only
    constructor
    · split <;> simp only [List.length_cons] <;> omega
    · rw [List.length_cons,show (xs.length+1)*(K+3)=xs.length*(K+3)+(K+3) from Nat.succ_mul ..]
      have h:=ih.2;omega

theorem collectKeys_work (key : Fin n→Word×ℕ) (rows : List (Fin n)) (W K : ℕ)
    (hw : ∀ x,(key x).1.length≤W) (hk : ∀ x,(key x).2≤K) :
    (collectKeys key rows).1.length=rows.length ∧
    (∀ x∈(collectKeys key rows).1,x.length≤W) ∧ (collectKeys key rows).2≤1+rows.length*(K+2) := by
  induction rows with
  | nil=>simp [collectKeys]
  | cons x xs ih=>
    have C:=hk x
    unfold collectKeys
    dsimp only
    refine ⟨by simp [ih.1],?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hw x
      · exact ih.2.1 a ha
    · rw [List.length_cons,show (xs.length+1)*(K+2)=xs.length*(K+2)+(K+2) from Nat.succ_mul ..]
      have h:=ih.2.2;omega

theorem maxKey_work (xs : List Word) (W : ℕ) (h : ∀ a∈xs,a.length≤W) :
    (maxKey xs).1.length≤W ∧ (maxKey xs).2≤1+xs.length*(20*W+4) := by
  induction xs with
  | nil=>simp [maxKey]
  | cons x xs ih=>
    have hx:=h x (List.mem_cons_self ..)
    obtain ⟨L,C⟩:=ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    have R:=wordLT_work (maxKey xs).1 x W L hx
    unfold maxKey
    dsimp only
    constructor
    · split <;> assumption
    · rw [List.length_cons,show (xs.length+1)*(20*W+4)=xs.length*(20*W+4)+(20*W+4) from Nat.succ_mul ..]
      omega

theorem wordEq_work (a b : Word) (W : ℕ) (ha : a.length≤W) (hb : b.length≤W) :
    (wordEq a b).2≤40*W+7 := by
  have H:=wordLT_work a b W ha hb
  have K:=wordLT_work b a W hb ha
  change (wordLT a b).2+(wordLT b a).2+3≤_
  omega

theorem groupScan_work (key : Fin n→Word×ℕ) (target : Word) (xs : List (Fin n)) (W K : ℕ)
    (ht : target.length≤W) (hw : ∀ x,(key x).1.length≤W) (hk : ∀ x,(key x).2≤K) :
    (groupScan key target xs).1.length≤xs.length ∧
    (groupScan key target xs).2≤1+xs.length*(K+40*W+10) := by
  induction xs with
  | nil=>simp [groupScan]
  | cons x xs ih=>
    have H:=wordEq_work (key x).1 target W (hw x) ht
    have J:=hk x
    unfold groupScan
    dsimp only
    constructor
    · split <;> simp only [List.length_cons] <;> omega
    · rw [List.length_cons,show (xs.length+1)*(K+40*W+10)=xs.length*(K+40*W+10)+(K+40*W+10) from Nat.succ_mul ..]
      have I:=ih.2;omega

def groupBill (n P W K : ℕ) := 1+P*(K+40*W+10)+(P+1)^2*(n+1)

theorem groupPaid_work (key : Fin n→Word×ℕ) (target : Word) (xs : List (Fin n)) (W K : ℕ)
    (ht : target.length≤W) (hw : ∀ x,(key x).1.length≤W) (hk : ∀ x,(key x).2≤K) :
    (groupPaid xs key target).1.length≤xs.length ∧
    (groupPaid xs key target).2≤groupBill n xs.length W K := by
  obtain ⟨L,C⟩:=groupScan_work key target xs.dedup W K ht hw hk
  have R:=(List.dedup_sublist xs).length_le
  have B:=Nat.mul_le_mul_right (K+40*W+10) R
  refine ⟨L.trans R,?_⟩
  change (groupScan key target xs.dedup).2+(xs.length+1)^2*(n+1)≤_
  unfold groupBill;omega

theorem terminalGreedy_work (d : Fin n→Fin n→ℕ×ℕ) (xs : List (Fin n)) (K : ℕ)
    (h : ∀ x y,(d x y).2≤K) :
    (terminalGreedy d xs).2≤1+xs.length*Greedy.pickFee xs.length K := by
  cases xs with
  | nil=>simp [terminalGreedy]
  | cons x xs=>
    have H:=Greedy.runQ_work d K (xs.length+1) xs.length [x] xs (by simp;omega) h
    change (Greedy.runQ d xs.length [x] xs).2≤1+(xs.length+1)*Greedy.pickFee (xs.length+1) K
    exact H.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) 1)

theorem pickFee_mono (a b K : ℕ) (h : a≤b) : Greedy.pickFee a K≤Greedy.pickFee b K := by
  unfold Greedy.pickFee
  have H:=Nat.mul_le_mul_right (2*K+4) (Nat.mul_le_mul h h)
  have J:=Nat.mul_le_mul_left 3 h
  have Q : 5*(a+1)*(a+1)≤5*(b+1)*(b+1):=Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.succ_le_succ h)) (Nat.succ_le_succ h)
  omega

def binStepBill (n P W K D : ℕ) :=
  groupBill n P W K+(1+P*Greedy.pickFee P D)+(P+1)*(n+1)+3

theorem terminalBinsOrder_work (d : Fin n→Fin n→ℕ×ℕ) (rows : List (Fin n)) (key : Fin n→Word×ℕ)
    (ws : List Word) (W K D : ℕ) (hw : ∀ x,(key x).1.length≤W)
    (hk : ∀ x,(key x).2≤K) (hd : ∀ x y,(d x y).2≤D)
    (ht : ∀ w∈ws,w.length≤W) :
    (terminalBinsOrder d rows key ws).1.length≤ws.length*rows.length ∧
    (terminalBinsOrder d rows key ws).2≤1+ws.length*binStepBill n rows.length W K D := by
  induction ws with
  | nil=>simp [terminalBinsOrder]
  | cons w ws ih=>
    let g:=groupPaid rows key w
    let a:=terminalGreedy d g.1
    let p:=terminalBinsOrder d rows key ws
    have H:=groupPaid_work key w rows W K (ht w (List.mem_cons_self ..)) hw hk
    have A:=terminalGreedy_work d g.1 D hd
    have AL : a.1.length≤rows.length := by
      change (terminalGreedy d g.1).1.length≤_
      rw [terminalGreedy_read]
      exact (Greedy.order_length_cap _ _).trans H.1
    have R:=ih (fun u hu=>ht u (List.mem_cons_of_mem _ hu))
    have ac : a.2≤1+rows.length*Greedy.pickFee rows.length D :=
      A.trans (Nat.add_le_add_left (Nat.mul_le_mul H.1 (pickFee_mono _ _ _ H.1)) 1)
    have G:=Nat.mul_le_mul_right (n+1) (Nat.add_le_add_right AL 1)
    constructor
    · change (a.1++p.1).length≤_
      rw [List.length_append,List.length_cons,Nat.succ_mul]
      have h : p.1.length≤ws.length*rows.length:=R.1;omega
    · change a.2+p.2+g.2+(a.1.length+1)*(n+1)+3≤_
      have rc : p.2≤1+ws.length*binStepBill n rows.length W K D:=R.2
      have gc : g.2≤groupBill n rows.length W K:=H.2
      rw [List.length_cons,show (ws.length+1)*binStepBill n rows.length W K D=ws.length*binStepBill n rows.length W K D+binStepBill n rows.length W K D from Nat.succ_mul ..]
      have S : binStepBill n rows.length W K D=groupBill n rows.length W K+(1+rows.length*Greedy.pickFee rows.length D)+(rows.length+1)*(n+1)+3:=rfl
      apply le_trans (b:=1+ws.length*binStepBill n rows.length W K D+(groupBill n rows.length W K+(1+rows.length*Greedy.pickFee rows.length D)+(rows.length+1)*(n+1)+3))
      · omega
      · rw [←S];omega
#print axioms terminalBinsOrder_work
#print axioms groupPaid_work
#print axioms terminalGreedy_work
end KiwiLean.R412.BitWork
