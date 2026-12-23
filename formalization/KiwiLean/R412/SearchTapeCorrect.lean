import KiwiLean.R412.SearchTapeAffineCost
import KiwiLean.R412.SearchTapePhysicalBox
import KiwiLean.R412.LPAdaptiveCharges

/-! Every inner Frank–Wolfe step evaluated on bit arrays, with its exact
binary stopping comparison and conditional affine move. This kernel is
also used on valid initial LPs whose chart guesses are false. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m : ℕ}

structure CorrectFields (lp : TapeRow m→TapeRow m×ℕ) (lpFun : Point m→Point m)
    (A : ℕ) (tol step : Fraction) : Prop where
  read : ∀u,u.ok→(lp u).1.ok ∧ (lp u).1.point=lpFun u.point
  threshold : tol.read=tolerance A
  fraction : step.read=Adaptive.step m A
  valid : tol.valid

theorem correctStep_exact {lp : TapeRow m→TapeRow m×ℕ} {lpFun : Point m→Point m} {A : ℕ} {tol step : Fraction}
    (H : CorrectFields lp lpFun A tol step) (z x : TapeRow m) (zo : z.ok) (xo : x.ok) :
    let t:=(correctStep lp tol step z x).1
    let v:=lpFun (direction x.point z.point)
    (t.1=true ↔ gap x.point z.point v≤tolerance A) ∧ t.2.ok ∧
      (t.1=false → t.2.point=move x.point v (Adaptive.step m A)) := by
  intro t v
  let d:=deltaRow x z; let u:=lp d.1; let g:=gapWords x d.1 u.1
  have ⟨D,E⟩:=deltaRow_spec x z xo zo
  obtain ⟨U,F⟩:=H.read _ D
  have eq : u.1.point=v := F.trans (congrArg lpFun E)
  have ⟨G,ve⟩:=gapWords_spec x d.1 u.1
  have val : g.1.read=gap x.point z.point v := by rw [ve,E,eq]; rfl
  have tt:=leQ_read G.1 H.valid
  rw [val,H.threshold] at tt
  have V:=moveWords_spec x u.1 step xo U
  by_cases q : (leQ g.1 tol).1=true
  · have hh : t=(true,x) := ite_eq_left q
    simp [hh,xo,tt.mp q]
  have hh : t=(false,(moveWords x u.1 step).1) := ite_eq_right q
  rw [hh]
  refine ⟨⟨fun h=>by contradiction,fun yes=>False.elim (q (tt.mpr yes))⟩,V.1,fun _=>?_⟩
  exact V.2.trans (by rw [eq,H.fraction])

theorem correctWords_exact {lp : TapeRow m→TapeRow m×ℕ} {lpFun : Point m→Point m} {A : ℕ} {tol step : Fraction}
    (H : CorrectFields lp lpFun A tol step) (z x : TapeRow m) (zo : z.ok) (xo : x.ok) (j : ℕ) :
    ((correctWords lp tol step z j x).1.map TapeRow.point)=correct lpFun A z.point j x.point ∧
    ∀u∈(correctWords lp tol step z j x).1,u.ok := by
  induction j generalizing x with
  | zero=>simp [correctWords,correct]
  | succ j ih=>
    let t:=correctStep lp tol step z x
    obtain ⟨C,V,E⟩:=correctStep_exact H z x zo xo
    rw [correctWords,correct]; dsimp only
    by_cases q : t.1.1=true
    · have hnot:=not_lt_of_ge (C.mp q)
      rw [ite_eq_left q,ite_eq_right hnot]; exact ⟨rfl,by simpa using xo⟩
    have q' : t.1.1=false := Bool.eq_false_iff.mpr q
    have go:=lt_of_not_ge (fun e=>q (C.mpr e))
    rw [ite_eq_right q,ite_eq_left go]
    have R:=ih t.1.2 V
    have Y:t.1.2.point=move x.point (lpFun (direction x.point z.point)) (Adaptive.step m A):=E q'
    exact ⟨R.1.trans (congrArg (correct lpFun A z.point j) Y),R.2⟩

#print axioms correctWords_exact
end KiwiLean.R412.BitWork
