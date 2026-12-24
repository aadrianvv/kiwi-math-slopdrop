import KiwiLean.R412.SearchTapeCollectPages
import KiwiLean.R412.SearchTapeBatchBudget
import KiwiLean.R412.SearchTapeHomogeneous
import KiwiLean.R412.GuardReports

/-! All fresh colour functions presented to the terminal verifier are
decoded from successful actual batch records at the fixed dyadic resolutions.
The data structure is a finite list ordered by the true ordinal of the
paint scale, not a read callback over unconstrained random colours. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Shifts Shifts.Exact Perturbation.Exact Bump.Exact PrivateGrid
variable {X E I L:Type} {l M t m N:ℕ} {n:E→ℕ}

def resolutionTape (j:ℕ) : Fraction:=⟨⟨false,highBit j⟩,highBit 3⟩

theorem resolutionTape_word (j:Fin (l+4)) :
    (resolutionTape j).valid ∧ (resolutionTape j).read=resolution j ∧ (resolutionTape j).width≤l+8 := by
  refine ⟨show 0<value (highBit 3) by rw [highBit_num];decide,?_,?_⟩
  · simp [resolutionTape,Fraction.read,Signed.read,highBit_num,Rat.mkRat_eq_div,resolution]
  change max (highBit j).length (highBit 3).length≤_
  rw [highBit_width,highBit_width];have J:=j.isLt;omega

def paintBatch (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (j:Fin (l+4)) :=
  let v:=firstBatch hm xs root eq tag (resolutionTape j) (coins j) d
  (v.1,v.2+2*j.val+9)

def storedPaint (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) :=
  let P:=collectPages (paintBatch hm xs root eq tag coins d) (List.finRange (l+4))
  (P.1,P.2+(l+5)*(l+6)+3)

def paintCell (rows:List (Fin (l+4)×SplitRows X M)) (root:X)
    (level:Fin (l+4)→Fin (l+4)→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (j:Fin (l+4)) (i:Fin M) (x:X) :=
  let g:=firstCell level (⟨[],[]⟩:SplitRows X M) j rows
  let v:=firstCell tag root (i,x) g.1.names
  (v.1,g.2+v.2+3)

theorem storedPaint_read [Fintype X] [DecidableEq X] (hm:0<M) (xs:List X) (root:X) (all:∀a,a∈xs) (once:xs.Nodup)
    (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ) (level:Fin (l+4)→Fin (l+4)→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (T:∀a b,(tag a b).1=true ↔ a=b)
    (J:∀a b,(level a b).1=true ↔ a=b)
    (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (u:Blocks X l M t)
    (cv:∀j k i x,value (coins j k i x).1=(u j k i x).val) (ok:∀x y,(d x y).1.valid) :
    (storedPaint hm xs root eq tag coins d).1.map (fun rows j i x=>(paintCell rows root level tag j i x).1)=
      paint (fun x y=>(d x y).1.read) xs hm u := by
  let f:=paintBatch hm xs root eq tag coins d
  let z:=collectPages f (List.finRange (l+4))
  let D (x y:X):=(d x y).1.read
  let get (j:Fin (l+4)):=takeFirst D (resolution j) xs hm (u j)
  have project (j:Fin (l+4)) :
      (f j).1.map (fun p=>p.decode root hm eq tag)=get j := by
    obtain ⟨valid,v,_⟩:=resolutionTape_word j
    exact (firstBatch_read hm xs root all once eq tag E T _ (coins j) d (u j) valid (cv j) ok).trans
      (congrArg (fun q=>takeFirst D q xs hm (u j)) v)
  have isE (j) : (f j).1.isSome=(get j).isSome := by rw [←project,Option.isSome_map]
  have C : z.1.isSome=true ↔ ∀j,(get j).isSome=true := by
    rw [show z.1.isSome=(collectPages f (List.finRange (l+4))).1.isSome from rfl,collectPages_true]
    simp [isE]
  change z.1.map _=_
  unfold paint
  rw [memo_eq (fun j:Fin (l+4)=>List.mem_finRange j)]
  cases h:z.1 with
  | none=>
    have no : ¬∀j,(get j).isSome=true := fun t=>by have s:=C.mpr t;rw [h] at s;contradiction
    rw [dite_eq_right no];rfl
  | some rows=>
    have yes : ∀j,(get j).isSome=true := C.mp (h ▸ rfl)
    rw [dite_eq_left yes];apply congrArg some;funext j i x
    let r:=firstCell level (⟨[],[]⟩:SplitRows X M) j rows
    have H:(f j).1=some r.1 := collectPages_lookup level J f _ rows h _ j (List.mem_finRange j)
    have S:get j=some (r.1.decode root hm eq tag) := (project j).symm.trans (congrArg (Option.map _) H)
    have Z:(get j).get (yes j)=r.1.decode root hm eq tag :=
      Option.some.inj ((Option.some_get (yes j)).trans S)
    exact (congrArg (fun a:Split X M=>a.colors i x) Z).symm

def paintShelf (n l M t w c k e:ℕ) :=
  let v:=max (l+8) w
  let rate:=1+t*(batchFee n M v c k e+3)+(t+1)*(t+2)+3+2*(l+4)+9
  1+(l+4)*(rate+4)+(l+5)*(l+6)+3

theorem storedPaint_fee (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (w c k e:ℕ)
    (C:∀j u i x,(coins j u i x).1.length≤M+5 ∧ (coins j u i x).2≤c)
    (D:∀x y,(d x y).1.width≤w ∧ (d x y).2≤k) (E:∀x y,(eq x y).2≤e) (T:∀a b,(tag a b).2≤e) :
    (storedPaint hm xs root eq tag coins d).2≤paintShelf xs.length l M t w c k e := by
  let v:=max (l+8) w
  let part:=1+t*(batchFee xs.length M v c k e+3)+(t+1)*(t+2)+3+2*(l+4)+9
  have B (j:Fin (l+4)) : (paintBatch hm xs root eq tag coins d j).2≤part := by
    have H:=firstBatch_fee hm xs root eq tag (resolutionTape j) (coins j) d v c k e
      ((resolutionTape_word j).2.2.trans (le_max_left ..)) (C j)
      (fun x y=>⟨(D x y).1.trans (le_max_right ..),(D x y).2⟩) E T
    change (firstBatch _ _ _ _ _ _ _ _).2+2*j.val+9≤_
    change _≤1+t*(batchFee xs.length M v c k e+3)+(t+1)*(t+2)+3 at H
    dsimp only [part];have J:=j.isLt;omega
  have J:=collectPages_fees (paintBatch hm xs root eq tag coins d) (List.finRange (l+4)) part
    (fun j _=>B j)
  rw [List.length_finRange] at J
  exact Nat.add_le_add_right (Nat.add_le_add_right J _) 3

#print axioms storedPaint_read
#print axioms storedPaint_fee
end KiwiLean.R412.BitWork
