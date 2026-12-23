import KiwiLean.R412.SearchTapePaintPages
import KiwiLean.R412.SearchTapeMetricGuard
import KiwiLean.R412.SearchTapeFiniteRound

/-! The terminal colour bank is only attempted on the genuinely computed
terminal pseudometric. An invalid numerical table is a hard rejection,
whereas an exhausted good-table padding search must retry. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Shifts.Exact Perturbation.Exact Bump.Exact PrivateGrid
variable {X E I L:Type} {l M t m N:ℕ} {n:E→ℕ}

def checkedPaint (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) :
    Guarded (List (Fin (l+4)×SplitRows X M))×ℕ :=
  let v:=metricWords xs d
  if v.1 then let r:=storedPaint hm xs root eq tag coins d
              (r.1.map some,v.2+r.2+4)
  else (some none,v.2+3)

theorem checkedPaint_read [Fintype X] [DecidableEq X] (hm:0<M) (B:Tables X I L E N m n)
    (s:Report X E M m) (xs:List X) (root:X) (listed:xs=B.vertices) (all:∀a,a∈xs) (once:xs.Nodup)
    (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ) (level:Fin (l+4)→Fin (l+4)→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (T:∀a b,(tag a b).1=true ↔ a=b)
    (J:∀a b,(level a b).1=true ↔ a=b)
    (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (u:Blocks X l M t)
    (cv:∀j k i x,value (coins j k i x).1=(u j k i x).val)
    (ok:∀x y,(d x y).1.valid) (rd:∀x y,(d x y).1.read=s.d x y) :
    mapGuard (fun rows j i x=>(paintCell rows root level tag j i x).1) (checkedPaint hm xs root eq tag coins d).1=
      Menu.tryPaint B hm (some s) u :=by
  have P:=storedPaint_read hm xs root all once eq tag level E T J coins d u cv ok
  have table:(fun x y=>(d x y).1.read)=s.d:=funext fun x=>funext (rd x)
  rw [table] at P
  have C:=metricWords_true xs all d s.d ok rd
  unfold checkedPaint Menu.tryPaint;dsimp only;rw [C,←listed]
  by_cases good:metricOK s.d=true
  · rw [ite_eq_left good,ite_eq_left good]
    cases a:(storedPaint hm xs root eq tag coins d).1 with
    | none=>rw [a] at P;exact (congrArg (Option.map some) P)
    | some r=>rw [a] at P;exact (congrArg (Option.map some) P)
  rw [ite_eq_right good,ite_eq_right good];rfl

theorem checkedPaint_fee (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (w c k e:ℕ) (w1:1≤w)
    (C:∀j u i x,(coins j u i x).1.length≤M+5 ∧ (coins j u i x).2≤c)
    (D:∀x y,(d x y).1.width≤w ∧ (d x y).2≤k) (E:∀x y,(eq x y).2≤e) (T:∀a b,(tag a b).2≤e) :
    (checkedPaint hm xs root eq tag coins d).2≤metricBill xs.length k w+paintShelf xs.length l M t w c k e+4:=by
  have A:=metricWords_cost xs d k w w1 (fun x y=>(D x y).2) (fun x y=>(D x y).1)
  have B:=storedPaint_fee hm xs root eq tag coins d w c k e C D E T
  unfold checkedPaint;dsimp only;split
  · exact Nat.add_le_add_right (Nat.add_le_add A B) 4
  omega

#print axioms checkedPaint_read
#print axioms checkedPaint_fee
end KiwiLean.R412.BitWork
