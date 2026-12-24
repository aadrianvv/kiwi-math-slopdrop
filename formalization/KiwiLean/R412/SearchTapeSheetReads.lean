import KiwiLean.R412.SearchTapeSupplyRows

/-! Literal addressed reads of all three independent sections from the
single parsed packet. Grid slots at more than one test or colour query
return the very same stored word, including for losing candidates. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation Perturbation.Exact Adaptive
variable {X E:Type} {R M N m l w T t:ℕ}

def ordinalTest {k:ℕ} (a b:Fin k):Bool×ℕ:=eqAddr a.val b.val
theorem ordinalTest_true {k:ℕ} (a b:Fin k): (ordinalTest a b).1=true ↔ a=b:=(eqAddr_read ..).1.trans Fin.ext_iff.symm
theorem ordinalTest_work {k:ℕ} (a b:Fin k): (ordinalTest a b).2≤2*k+2:=(eqAddr_read ..).2.trans (by have b':=b.isLt;omega)
def optionalTest {K:Type} (eq:K→K→Bool×ℕ):Option K→Option K→Bool×ℕ
  | none,none=>(true,2)
  | some a,some b=>let z:=eq a b;(z.1,z.2+3)
  | _,_=>(false,2)
theorem optionalTest_spec {K:Type} (eq:K→K→Bool×ℕ) (H:∀a b,(eq a b).1=true ↔ a=b)
    (a b:Option K):(optionalTest eq a b).1=true ↔ a=b:=by cases a <;>cases b <;>simp [optionalTest,H]
theorem optionalTest_fee {K:Type} (eq:K→K→Bool×ℕ) {c:ℕ} (H:∀a b,(eq a b).2≤c)
    (a b:Option K):(optionalTest eq a b).2≤c+3:=by cases a <;>cases b <;>first|exact Nat.add_le_add_right (H _ _) 3|simp [optionalTest]
theorem bothKeys_fee {A B:Type} (p:A→A→Bool×ℕ) (q:B→B→Bool×ℕ) {c d:ℕ}
    (P:∀a b,(p a b).2≤c) (Q:∀a b,(q a b).2≤d) (u v:A×B) : (bothKeys p q u v).2≤c+d+3 :=
  Nat.add_le_add_right (Nat.add_le_add (P ..) (Q ..)) 3

def clockTest (eq:X→X→Bool×ℕ):ClockAddr X R M N T→ClockAddr X R M N T→Bool×ℕ:=
  bothKeys ordinalTest (bothKeys ordinalTest (bothKeys (optionalTest (optionalTest (bothKeys ordinalTest eq))) (batchKeyEq eq)))
def paintTest (eq:X→X→Bool×ℕ):PaintAddr X l M t→PaintAddr X l M t→Bool×ℕ:=bothKeys ordinalTest (batchKeyEq eq)
def slotTest (ex:X→X→Bool×ℕ) (ee:E→E→Bool×ℕ):Slots X E l M→Slots X E l M→Bool×ℕ:=
  bothKeys ee (bothKeys ordinalTest (bothKeys ordinalTest ex))

def SupplySheet.clockWord (p:SupplySheet X E R M N l T t) (eq:X→X→Bool×ℕ) (a:ClockAddr X R M N T) :=
  fetchField (clockTest eq) (M+5) p.clock a
def SupplySheet.paintWord (p:SupplySheet X E R M N l T t) (eq:X→X→Bool×ℕ) (a:PaintAddr X l M t) :=
  fetchField (paintTest eq) (M+5) p.paint a
def SupplySheet.slotWord (p:SupplySheet X E R M N l T t) (ex:X→X→Bool×ℕ) (ee:E→E→Bool×ℕ) (w:ℕ) (a:Slots X E l M):=
  fetchField (slotTest ex ee) w p.slot a

theorem fetchListed {K:Type} (eq:K→K→Bool×ℕ) (good:∀a b,(eq a b).1=true ↔ a=b) {b:ℕ} (u:K→CoinField b)
    (ks:List K) (i:K) (hi:i∈ks): (fetchField eq b (ks.map (fun k=>(k,List.ofFn (u k)))) i).1=List.ofFn (u i):=by
  have H:=fetchField_read eq good u ks [] i hi;rw [parseFields_read] at H;exact H

theorem sheetWords_read [Fintype X] (xs:List X) (es:List E) (xx:∀x,x∈xs) (eall:∀e,e∈es)
    (ex:X→X→Bool×ℕ) (ee:E→E→Bool×ℕ) (Xval:∀a b,(ex a b).1=true ↔ a=b) (Eval:∀a b,(ee a b).1=true ↔ a=b)
    (u:RawSupply X E M N m l w T t) (tail:Word):
    let R:=outer m (cutBound N (Fintype.card X))
    let sh:=(receiveSheet xs es R M N l w T t (serializeSupply xs es u++tail)).1.1
    (∀i,(sh.clockWord ex i).1=List.ofFn (clockField u.1 i)) ∧
    (∀i,(sh.paintWord ex i).1=List.ofFn (paintField u.2.1 i)) ∧
    ∀i,(sh.slotWord ex ee w i).1=List.ofFn (u.2.2 i) := by
  dsimp only;rw [receiveSheet_spec]
  refine ⟨fun i=>fetchListed _ ?_ _ _ i (clockNames_all xs xx i),fun i=>fetchListed _ ?_ _ _ i (paintNames_all xs xx i),
    fun i=>fetchListed _ ?_ _ _ i (slotNames_all xs xx es eall i)⟩
  · exact bothKeys_eq _ _ ordinalTest_true (bothKeys_eq _ _ ordinalTest_true (bothKeys_eq _ _
      (optionalTest_spec _ (optionalTest_spec _ (bothKeys_eq _ _ ordinalTest_true Xval))) (batchKeyEq_ok _ Xval)))
  · exact bothKeys_eq _ _ ordinalTest_true (batchKeyEq_ok _ Xval)
  exact bothKeys_eq _ _ Eval (bothKeys_eq _ _ ordinalTest_true (bothKeys_eq _ _ ordinalTest_true Xval))

def clockCompare (R M N T k:ℕ):=(2*R+2)+((2*(N+1)+2)+((((2*M+2)+k+3)+3+3)+(2*T+2*M+k+10)+3)+3)+3
def paintCompare (l M t k:ℕ):=(2*(l+4)+2)+(2*t+2*M+k+10)+3
def slotCompare (l M v e:ℕ):=e+((2*(l+4)+2)+((2*M+2)+v+3)+3)+3

theorem sheetWords_fee (sh:SupplySheet X E R M N l T t) (ex:X→X→Bool×ℕ) (ee:E→E→Bool×ℕ) (cx ce w:ℕ)
    (Xcost:∀a b,(ex a b).2≤cx) (Ecost:∀a b,(ee a b).2≤ce):
    (∀i,(sh.clockWord ex i).2≤(1+sh.clock.length*(clockCompare R M N T cx+3))+(2+3*(M+5))+3) ∧
    (∀i,(sh.paintWord ex i).2≤(1+sh.paint.length*(paintCompare l M t cx+3))+(2+3*(M+5))+3) ∧
    ∀i,(sh.slotWord ex ee w i).2≤(1+sh.slot.length*(slotCompare l M cx ce+3))+(2+3*w)+3 := by
  refine ⟨fun i=>fetchField_work _ _ _ ?_ _ i,fun i=>fetchField_work _ _ _ ?_ _ i,fun i=>fetchField_work _ _ _ ?_ _ i⟩
  · exact bothKeys_fee _ _ ordinalTest_work (bothKeys_fee _ _ ordinalTest_work (bothKeys_fee _ _
      (optionalTest_fee _ (optionalTest_fee _ (bothKeys_fee _ _ ordinalTest_work Xcost))) (batchKeyEq_fee _ cx Xcost)))
  · exact bothKeys_fee _ _ ordinalTest_work (batchKeyEq_fee _ cx Xcost)
  exact bothKeys_fee _ _ Ecost (bothKeys_fee _ _ ordinalTest_work (bothKeys_fee _ _ ordinalTest_work Xcost))

#print axioms sheetWords_read
#print axioms sheetWords_fee
end KiwiLean.R412.BitWork
