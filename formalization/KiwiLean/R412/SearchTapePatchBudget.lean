import KiwiLean.R412.SearchTapeWallBudget
import KiwiLean.R412.SearchTapePatchValue
import KiwiLean.R412.SearchTapeProfileBudget

/-! All repeated monochromaticity tests, per-label extrema and both
complement walls are counted on arbitrary prepared data. The final min
copies an existing word; it is not assigned constant-cost arithmetic. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Threshold
variable {X I : Type}

def flagFee (k:ℕ):=3*k+6
def uniformFee (n k:ℕ):=(1+n*(flagFee k+3))+(1+n*((1+n*(3*k+6))+3))+3

theorem PatchPorts.Limits.sampleFlag_fee {p:PatchPorts X} {w k} (H:p.Limits w k) (point:I→X→Bool×ℕ)
    (i:I) (x:X) (P:(point i x).2≤k) : (p.sampleFlag point i x).2≤flagFee k := by
  have C:=H.carrier x;have R:=H.region x;change _+(_+_+3)+3≤3*k+6;omega

theorem PatchPorts.Limits.uniform_fee {p:PatchPorts X} {w k} (H:p.Limits w k) (xs:List X)
    (point:I→X→Bool×ℕ) (i:I) (P:∀x∈xs,(point i x).2≤k) :
    (p.uniformWord point xs i).2≤uniformFee xs.length k := by
  let l:=filterWire (p.sampleFlag point i) xs
  have F:=filterWire_fee (p.sampleFlag point i) xs (flagFee k) (fun u hu=>H.sampleFlag_fee point i u (P u hu))
  have L:l.1.length≤xs.length := by rw [show l.1=xs.filter _ from filterWire_eq ..];exact List.length_filter_le ..
  have K (a b) : (p.sameColour a b).2≤3*k+3 := by
    have d:=H.colour a;have e:=H.colour b;have g:=H.eq (p.colour a).1 (p.colour b).1
    change _+_+_+3≤_;omega
  have C (u) : (everyQ (p.sameColour u) l.1).2≤1+xs.length*(3*k+6) :=
    (finiteQ_charge _ _ (3*k+3) (fun v _=>K u v)).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ L) 1)
  have D:=(finiteQ_charge (fun a=>everyQ (p.sameColour a) l.1) l.1 (1+xs.length*(3*k+6))
    (fun a _=>C a)).1
  have E:=D.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ L) 1)
  exact Nat.add_le_add_right (Nat.add_le_add F E) 3

def markKernel (n w k:ℕ):=k+flagFee k+ownFee n w k
def markBill (n r w k:ℕ):=(1+r*(recCap n w (markKernel n w k)+3))+(1+r*(uniformFee n k+7))+3

theorem PatchPorts.Limits.markPage_fee {p:PatchPorts X} {w k} (H:p.Limits w k) (ww:1≤w)
    (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ) (xs:List X) (z:X) (names:List I) (θ:Fraction)
    (wθ:θ.valid ∧ θ.width≤w) (M:∀i∈names,(mass i).1.width≤w ∧ (mass i).2≤k)
    (P:∀i∈names,∀x∈xs,(point i x).2≤k) :
    let a:=p.markPage mass point xs z names θ
    a.1.length=names.length ∧ (∀v∈a.1,v.2.fits w) ∧ a.2≤markBill xs.length names.length w k := by
  let t:=markKernel xs.length w k;let src:=markSeeds mass (p.sampleFlag point) (p.ownClock xs θ) xs z names
  have kk:k≤t:=by dsimp only [t,markKernel];omega
  have fk:flagFee k≤t:=by dsimp only [t,markKernel];omega
  have ok:ownFee xs.length w k≤t:=Nat.le_add_left _ _
  have B:=markSeeds_fee mass (p.sampleFlag point) (p.ownClock xs θ) xs z names w t
    (fun i hi=>⟨(M i hi).1,(M i hi).2.trans kk⟩) (fun i hi x hx=>(H.sampleFlag_fee point i x (P i hi x hx)).trans fk)
    (fun u=>let q:=H.ownClock_fee xs θ wθ u;⟨q.1,q.2.1,q.2.2.trans ok⟩)
  let f:=patchFlagged (p.uniformWord point xs)
  have srcE:src.1=names.map (fun i=>(recordAt mass (p.sampleFlag point) (p.ownClock xs θ) xs z i).1):=gather_rows ..
  have length:src.1.length=names.length:=by rw [srcE,List.length_map]
  have key (v) (hv:v∈src.1) : v.1∈names := by
    rw [srcE,List.mem_map] at hv;obtain ⟨i,hi,rfl⟩:=hv;exact hi
  have T:=gather_cost f src.1 (uniformFee xs.length k+4) (fun v hv=>Nat.add_le_add_right
    (H.uniform_fee xs point v.1 (P _ (key v hv))) 4)
  rw [length] at T
  have row:(p.markPage mass point xs z names θ).1=src.1.map (fun z=>(f z).1):=gather_rows ..
  refine ⟨by rw [row,List.length_map,length],?_,Nat.add_le_add_right (Nat.add_le_add B.1 T) 3⟩
  intro v hv;rw [row,List.mem_map] at hv;obtain ⟨a,ha,rfl⟩:=hv
  have W:=B.2 a ha
  change (if (p.uniformWord point xs a.1).1 then a.2.lo else zeroTape).width≤w ∧ _ ∧ _
  refine ⟨?_,W.2⟩
  split
  · exact W.1
  exact zeroTape_ok.2.2 ▸ ww

def patchWidth (r w:ℕ):=profileCap r w+(3*w+1)
def patchBill (n r w k:ℕ):=markBill n r w k+wallBill n w (fenceFee k)+profileFee r w+qUnit w+
  wallBill n (3*w+1) (k+2)+wallBill n (3*w+1) (k+2)+cmpCap (patchWidth r w)+cmpCap (patchWidth r w)+9

private theorem profileResult_valid (rows:List (I×MarkRecord)) (a b B s x:Fraction):
    (profileWord rows a b B s x).1.valid := (certified_product s (retainedWord rows a b B x).1).1

attribute [local irreducible] CellExpr.run CellExpr.limits CellExpr.mean PatchPorts.markPage PatchPorts.rawClock profileWord screenedWall lowQ mulQ

set_option maxHeartbeats 420000 in
theorem PatchPorts.Limits.valueWord_fee {p:PatchPorts X} {w k} (H:p.Limits w k) (ww:1≤w)
    (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ) (xs:List X) (z:X) (names:List I) (θ B s:Fraction)
    {D:Marking I ℚ} (mread:MarkInputs (p.markPage mass point xs z names θ).1 D)
    (V:θ.valid ∧ θ.width≤w) (F:B.valid ∧ B.width≤w) (sw:s.width≤w) (j x:X)
    (M:∀i∈names,(mass i).1.width≤w ∧ (mass i).2≤k) (P:∀i∈names,∀y∈xs,(point i y).2≤k) :
    (p.valueWord mass point xs z names θ B s j x).1.width≤patchWidth names.length w ∧
    (p.valueWord mass point xs z names θ B s j x).2≤patchBill xs.length names.length w k := by
  let marks:=p.markPage mass point xs z names θ;let r:=p.rawClock xs θ j x
  let v:=profileWord marks.1 zeroTape θ B s r.1;let cap:=mulQ s θ;let u:=3*w+1
  have Z:=H.markPage_fee ww mass point xs z names θ V M P
  have E:=H.rawClock_fee xs θ V j x
  have R:=profileWord_fee mread zeroTape θ B s r.1 w ww ⟨zeroTape_ok.2.1,zeroTape_ok.2.2 ▸ ww⟩
    V F ⟨E.1,E.2.1⟩ sw Z.2.1
  change v.1.width≤profileCap marks.1.length w ∧ v.2≤profileFee marks.1.length w at R
  rw [show marks.1.length=names.length from Z.1] at R
  have win:w≤u:=by dsimp only [u];omega
  have cw:cap.1.valid ∧ cap.1.width≤u:=⟨(certified_product s θ).1,raw_prod_width sw V.2⟩
  let a:=screenedWall xs (fun y=>negateTest (p.carrier y)) (p.old x) cap.1
  let b:=screenedWall xs (fun y=>negateTest (p.region y)) (p.profile x) cap.1
  have A:=screenedWall_fee xs (fun y=>negateTest (p.carrier y)) (p.old x) cap.1 u (k+2) cw
    (fun y _=>Nat.add_le_add_right (H.carrier y) 2)
    (fun y _=>⟨(H.old x y).1,(H.old x y).2.1.trans win,(H.old x y).2.2.trans (by omega)⟩)
  have B':=screenedWall_fee xs (fun y=>negateTest (p.region y)) (p.profile x) cap.1 u (k+2) cw
    (fun y _=>Nat.add_le_add_right (H.region y) 2)
    (fun y _=>⟨(H.profile x y).1,(H.profile x y).2.1.trans win,(H.profile x y).2.2.trans (by omega)⟩)
  let W:=patchWidth names.length w
  have ca:a.1.width≤W:=A.2.1.trans (Nat.le_add_left ..)
  have cb:b.1.width≤W:=B'.2.1.trans (Nat.le_add_left ..)
  have vv:v.1.width≤W:=R.1.trans (Nat.le_add_right ..)
  let c:=lowQ a.1 b.1
  have c1:c.1.valid:=(lowQ_holds Fraction.valid A.1 B'.1 A.1 B'.1)
  have c2:c.1.width≤W:=(lowQ_holds (fun t=>t.width≤W) A.1 B'.1 ca cb)
  have z1:=lowQ_holds (fun t=>t.width≤W) (profileResult_valid marks.1 zeroTape θ B s r.1) c1 vv c2
  have C:=mulQ_work s θ sw V.2;have cC: c.2≤cmpCap W:=(select_cost ca cb).1
  have cd: (lowQ v.1 c.1).2≤cmpCap W:=(select_cost vv c2).1
  change (lowQ v.1 c.1).1.width≤W ∧ marks.2+r.2+v.2+cap.2+a.2+b.2+c.2+(lowQ v.1 c.1).2+9≤patchBill xs.length names.length w k
  refine ⟨z1,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Z.2.2 E.2.2) R.2) C) A.2.2) B'.2.2) cC) cd) 9

#print axioms PatchPorts.Limits.markPage_fee
#print axioms PatchPorts.Limits.valueWord_fee
end KiwiLean.R412.BitWork
