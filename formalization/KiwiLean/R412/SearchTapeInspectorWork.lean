import KiwiLean.R412.SearchTapeProbeBill
import KiwiLean.R412.SearchTapeSplitDimensions
import KiwiLean.R412.LPCutPrecision

/-! A single explicit uniform bill for the full adaptive LP inspector.
The actual accepted row is integral-short by the original scan, even if
the current geometric guess is wrong. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Bump Bump.Exact Clock.ExactClock
variable {X:Type} [Fintype X] [DecidableEq X] {m M N:ℕ}

theorem flatMap_count {α β:Type} (l:List α) (f:α→List β) (n:ℕ) (H:∀a∈l,(f a).length=n) :
    (l.flatMap f).length=l.length*n := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    rw [List.flatMap_cons,List.length_append,H _ List.mem_cons_self,ih (fun u hu=>H _ (List.mem_cons_of_mem _ hu)),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

omit [Fintype X] [DecidableEq X] in
theorem probeOrder_count (xs:List X) (N:ℕ):(probeOrder xs N).length=(N+1)*(xs.length*xs.length) :=by
  let rows:=fun (j:Fin (N+1)) (x:X)=>xs.map (fun y=>(j,x,y))
  have R (j:Fin (N+1)) : (xs.flatMap (rows j)).length=xs.length*xs.length:=
    flatMap_count xs (rows j) xs.length (fun _ _=>List.length_map _)
  exact (flatMap_count (List.finRange (N+1)) (fun j=>xs.flatMap (rows j)) (xs.length*xs.length) (fun j _=>R j)).trans
    (congrArg (fun z=>z*(xs.length*xs.length)) (List.length_finRange (n:=N+1)))

def inspectorRate (m n M N levels s k:ℕ) :=
  let step:=stepBill levels N n M k k
  let c:=centerFee N step+k+step
  let p:=sepBill m n N s c
  (1+((N+1)*(n*n))*((step+p+3)+3))+6*(N+1)*(n+1)^2+3

omit [Fintype X] in
theorem wordInspect_fee (s:TapeTower X M) (hm:0<M) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (base:ℕ→X→X→Fin m×ℕ) (extra:ℕ→ℕ→X→X→X→Fin m×ℕ)
    (v:TapeRow m) (ok:v.ok) (xs:List X) (ne:1≤xs.length) (N levels w k:ℕ)
    (dim:s.Dim xs.length) (depth:s.layers.length≤levels) (W:∀i,Short w (v.point i))
    (EK:∀x z,(eq x z).2≤k) (TK:∀a b,(tag a b).2≤k)
    (BC:∀h≤N,∀u z,(base h u z).2≤k) (FC:∀h≤N,∀i<h,∀u z x,(extra h i u z x).2≤k) :
    (wordInspect s hm eq tag base extra v xs N).2 ≤ inspectorRate m xs.length M N levels w k :=by
  let n:=xs.length;let step:=stepBill levels N n M k k;let c:=centerFee N step+k+step
  have K:k≤c:=by dsimp only [c];omega
  let test:=probeAtKey s hm eq tag base extra v xs (N:=N)
  have pay (j:ProbeKey X N):(test j).2≤step+sepBill m n N w c+3 :=by
    let a:=selectAt s hm eq tag j.1 j.2.1;let get:=centerAt (seedAt s eq tag) (selectAt s hm eq tag) j.1 a.1 j.2.2
    have jN:j.1.val≤N:=Nat.le_of_lt_succ j.1.isLt
    have T:=storedTower_visits s hm eq tag n levels N k k dim depth EK TK j.1 jN
    have da:=T.2 j.2.1;have ca:=T.1 (s.pad hm eq j.1 j.2.1).1 j.2.1
    have cost:a.2≤step:=by change _+_+3≤step;dsimp only [step,stepBill];omega
    have mono:centerFee j.1 step≤centerFee N step:=by unfold centerFee climbTick;gcongr
    have big:centerFee N step≤c:=(Nat.le_add_right _ k).trans (Nat.le_add_right _ step)
    have cr (i): (get i).2≤c:= (storedCenter_work s hm eq tag n levels N k k dim depth EK TK j.1 jN a.1 j.2.2 i).trans (mono.trans big)
    have R:=probeFrom_bill eq E base extra get v ok xs ne j.2.1 j.1 w c W (fun u z=>(EK u z).trans K)
      (fun h le u z=>(BC h (le.trans jN) u z).trans K) (fun h le i hi u z y=>(FC h (le.trans jN) i hi u z y).trans K)
      (fun i _=>cr i)
    exact Nat.add_le_add_right (Nat.add_le_add cost R) 3
  have B:=firstSuccess_work test (probeOrder xs N) _ (fun j _=>pay j)
  rw [probeOrder_count] at B;exact Nat.add_le_add_right (Nat.add_le_add_right B _) 3

theorem wordInspect_short (s:TapeTower X M) (hm:0<M) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (base:ℕ→X→X→Fin m×ℕ) (extra:ℕ→ℕ→X→X→X→Fin m×ℕ)
    (d:Coordinates X m) (v:TapeRow m) (ok:v.ok) (xs:List X) (all:∀x,x∈xs) (L:xs.length=Fintype.card X)
    (B:∀h≤N,∀x z,(base h x z).1=d.base h x z) (F:∀h≤N,∀i<h,∀u x z,(extra h i u x z).1=d.extra h i u x z)
    (z:TapeRow m) (R:(wordInspect s hm eq tag base extra v xs N).1=some z):
    z.ok ∧ Coeffs z (cutBound N (Fintype.card X)) := by
  have O:=firstSuccess_valid (probeAtKey s hm eq tag base extra v xs) (probeOrder xs N) TapeRow.ok
    (fun i _ a ea=>(probeAtKey_read s hm eq tag E base extra d v ok xs L B F i).2 a (Option.mem_def.mpr ea)) z R
  have K:=wordInspect_read s hm eq tag E base extra d v ok xs L B F
  rw [R,Option.map_some] at K
  rcases Option.map_eq_some_iff.mp K.symm with ⟨⟨a,t⟩,ha,hv⟩
  change a=z.point at hv;refine ⟨O,?_⟩;change ∀j,Short _ (z.point j);rw [←hv];exact ExactLP.scan_short d all ha

#print axioms wordInspect_fee
#print axioms wordInspect_short
end KiwiLean.R412.BitWork
