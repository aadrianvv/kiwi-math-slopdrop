import KiwiLean.R412.SearchTapeMetricGuard
import KiwiLean.R412.SearchTapeProbeChooser
import KiwiLean.R412.SearchTapeTowerBudget

/-! Every separating-probe cost includes shortest-path reconstruction at
every earlier level, the complete flattened word (with repeated column
indices), the read of its target and the optional full signed separator. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Bump Bump.Exact Clock.ExactClock
variable {X:Type} [DecidableEq X] {m M N:ℕ}

theorem traceWord_length (eq:X→X→Bool×ℕ) (E:∀x y,(eq x y).1=true ↔ x=y)
    (links:X→X→List (Fin m)×ℕ) (direct:X→X→Fin m×ℕ) (v:TapeRow m) (ok:v.ok)
    (xs:List X) (x y:X) (ne:1≤xs.length) : (traceWord eq links direct v xs x y).1.length≤xs.length := by
  let f (i j:X):=(links i j).1;let d (i j:X):=(direct i j).1
  let tab:=vertexTable eq links direct v xs y (xs.length-1)
  have V:tab.1=Bellman.table f d v.point xs y (xs.length-1):=vertexTable_value eq E _ _ _ ok _ _ _
  change (lineMeter _ _ _ _ _ _ _).1.length≤_
  rw [lineMeter_value eq E _ _ _ ok,V]
  apply picked_length _ _ _ _ _ _ _ ne
  intro p hp;exact (all_path_lengths _ _ _ _ _ _ p hp).trans_lt (by omega)

def linkToll (N k:ℕ):=k+(1+N*(k+k+6))+3*(N+1)+3
def pathProbeBill (m n N s k:ℕ):=k+wholePathBill m n (N+1) (linkToll N k) s+3
def flatProbeBill (n N k:ℕ):=(1+(N+1)*(k+3))+2*((N+1)*n)+4*(N+2)^2+3
def sepWidth (s L:ℕ):=pathWidth s L+s+5
def sepBill (m n N s k:ℕ):=
  let L:=(N+1)*n;let w:=sepWidth s L
  k+k+flatProbeBill n N (pathProbeBill m n N s k)+onePathBill m s L+qUnit w+(2*m+2)+compareFee (3*w+2)+
    ((1+m*(countCoordBill m L+3))+(m+1)*(m+2)+3)+9

theorem probePaths_bill (eq:X→X→Bool×ℕ) (E:∀x y,(eq x y).1=true ↔ x=y)
    (base:ℕ→X→X→Fin m×ℕ) (extra:ℕ→ℕ→X→X→X→Fin m×ℕ) (center:ℕ→X×ℕ)
    (v:TapeRow m) (ok:v.ok) (xs:List X) (ne:1≤xs.length) (x:X) (h N s k:ℕ)
    (W:∀i,Short s (v.point i)) (hh:h≤N)
    (eqk:∀a b,(eq a b).2≤k) (bc:∀u v,(base h u v).2≤k)
    (ec:∀i<h,∀u v z,(extra h i u v z).2≤k) (cc:∀i≤h,(center i).2≤k) :
    (probePaths eq base extra center v xs x h).1.length≤xs.length ∧
    (probePaths eq base extra center v xs x h).2≤pathProbeBill m xs.length N s k := by
  let links:=makeLinks base extra center h
  have kk:k≤linkToll N k:=by unfold linkToll;omega
  have V (u z):(links u z).1.length≤N+1 ∧ (links u z).2≤linkToll N k:=by
    constructor
    · simp only [links,makeLinks_val,List.length_cons,List.length_map,List.length_range];omega
    exact (makeLinks_work base extra center h k k u z (bc u z)
      (fun i hi a=>ec i hi a u z) (fun i hi=>cc i hi.le)).trans (by unfold linkToll;gcongr)
  have B:=traceWord_fee eq E links (base h) v ok xs x (center h).1 s (N+1) (linkToll N k) W ne V
    (fun u z=>(bc u z).trans kk) (fun u z=>(eqk u z).trans kk)
  exact ⟨traceWord_length eq E _ _ v ok xs x (center h).1 ne,Nat.add_le_add_right (Nat.add_le_add (cc h le_rfl) B) 3⟩

theorem probeFrom_bill (eq:X→X→Bool×ℕ) (E:∀x y,(eq x y).1=true ↔ x=y) (base:ℕ→X→X→Fin m×ℕ)
    (extra:ℕ→ℕ→X→X→X→Fin m×ℕ) (center:ℕ→X×ℕ) (v:TapeRow m) (ok:v.ok) (xs:List X) (ne:1≤xs.length)
    (x:X) (j:Fin (N+1)) (s k:ℕ) (W:∀i,Short s (v.point i)) (eqk:∀a b,(eq a b).2≤k)
    (bc:∀h≤j.val,∀u v,(base h u v).2≤k) (ec:∀h≤j.val,∀i<h,∀u v z,(extra h i u v z).2≤k)
    (cc:∀i≤j.val,(center i).2≤k):
    (probeFrom eq base extra center v xs j x).2≤sepBill m xs.length N s k :=by
  let p:=probePaths eq base extra center v xs x;let n:=xs.length;let L:=(N+1)*n
  have jN:j.val≤N:=Nat.le_of_lt_succ j.isLt
  have HH:=tracedBundle_fee p j.val xs.length (pathProbeBill m n N s k) (fun i hi=>
    probePaths_bill eq E base extra center v ok xs ne x i N s k W (hi.trans jN) eqk (bc i hi) (ec i hi)
      (fun a ha=>cc a (ha.trans hi)))
  let z:=tracedBundle p j.val;let c:=pathTotal v z.1;let w:=sepWidth s L
  have len:z.1.length≤L:=HH.1.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ jN))
  have vv:z.2≤flatProbeBill n N (pathProbeBill m n N s k):=HH.2.trans (by unfold flatProbeBill;gcongr)
  have C:=pathTotal_spec v ok z.1
  have cw:c.1.width≤w := (C.1.2 _ (C.2 ▸ path_window v.point W z.1 len)).trans (by dsimp only [w,sepWidth];omega)
  have cf:c.2≤onePathBill m s L:=(pathTotal_work v ok W z.1 len).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 2)
  have ew:(bitsOf (1/8)).width≤w:=(show (bitsOf (1/8)).width≤4 from (certified_bits _).2 4 (by rw [bitsOf_read];norm_num [Within,one_div,Rat.num_inv,Rat.den_inv])).trans (by dsimp only [w,sepWidth];omega)
  let a:=center j;let key:=base j x a.1;let t:=v.fetch key.1;let a1:=addQ c.1 (bitsOf (1/8))
  have tw:t.1.width≤3*w+2:=((ok key.1).2 _ (W key.1).within).trans (by dsimp only [w,sepWidth];omega)
  have c1:=addQ_work c.1 (bitsOf (1/8)) cw ew
  have cz:=leQ_work t.1 a1.1 tw (raw_sum_width cw ew)
  have tF:=fetch_work v key.1;have ca:=cc j le_rfl;have ky:=bc j le_rfl x a.1
  let u:=rowWord key.1 z.1
  have ub:u.2≤(1+m*(countCoordBill m L+3))+(m+1)*(m+2)+3 := (rowWord_fee key.1 z.1).trans (by
    unfold countCoordBill qUnit;gcongr)
  let bill:=a.2+key.2+z.2+c.2+a1.2+t.2+(leQ t.1 a1.1).2
  have cap:bill≤k+k+flatProbeBill n N (pathProbeBill m n N s k)+onePathBill m s L+qUnit w+(2*m+2)+compareFee (3*w+2) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ca ky) vv) cf) c1) tF) cz
  unfold probeFrom;dsimp only;split
  · have base_le (p q:ℕ):p+8≤p+q+9:=by omega
    change bill+8≤_
    exact (Nat.add_le_add_right cap 8).trans (base_le _ ((1+m*(countCoordBill m L+3))+(m+1)*(m+2)+3))
  change bill+u.2+9≤_;exact Nat.add_le_add_right (Nat.add_le_add cap ub) 9

#print axioms probePaths_bill
#print axioms probeFrom_bill
end KiwiLean.R412.BitWork
