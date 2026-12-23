import KiwiLean.R412.SearchMetadataTemplates
import KiwiLean.R412.SearchRawOutput
import KiwiLean.R412.SearchStaticHalf
import KiwiLean.R412.SearchForestProbes

/-! Metred remote legs and frozen menu bits. A far leg includes the equality
case. The tests read the stored twice-coordinates and compare integer
counters, not rational specifications or values from a winning row. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
def farFlag (d : ℕ) (u v : Half×ℕ) :=
  let p:=shift u.1 d
  let q:=shift v.1 d
  let x:=halfLE p.1 v.1
  let y:=halfLE q.1 u.1
  (x.1||y.1,u.2+v.2+p.2+q.2+x.2+y.2+7)
theorem farFlag_true (d : ℕ) (u v : Half×ℕ) :
    (farFlag d u v).1=true ↔ (d:ℚ)/2≤|u.1.read-v.1.read| := by
  simp only [farFlag,Bool.or_eq_true,halfLE_val,shift_read]
  rcases le_total u.1.read v.1.read with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · rintro (a|a) <;>linarith [Nat.cast_nonneg (α:=ℚ) d]
    · intro a;left;linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · rintro (a|a) <;>linarith [Nat.cast_nonneg (α:=ℚ) d]
    · intro a;right;linarith

def farBill (d w c : ℕ) := c+c+(2*d+5)+(2*d+5)+(8*(w+d)+8)+(8*(w+d)+8)+7
theorem farFlag_work (d w c : ℕ) (u v : Half×ℕ)
    (hu:u.1.cap≤w) (hv:v.1.cap≤w) (cu:u.2≤c) (cv:v.2≤c) :
    (farFlag d u v).2≤farBill d w c := by
  have P:=shift_bounds u.1 d
  have Q:=shift_bounds v.1 d
  have A:=halfLE_work (shift u.1 d).1 v.1 (w+d) (P.1.trans (Nat.add_le_add_right hu d)) (by omega)
  have B:=halfLE_work (shift v.1 d).1 u.1 (w+d) (Q.1.trans (Nat.add_le_add_right hv d)) (by omega)
  simp only [farFlag,farBill,P.2,Q.2]
  omega

variable {X E : Type}
def chartTrigger (extra : Bool) (d : ℕ) (r : E→X→Half×ℕ) (ls : ChartWord X E) :=
  let a:=anyQ (fun p:E×X×X=>farFlag d (r p.1 p.2.1) (r p.1 p.2.2)) ls
  (extra||a.1,a.2+3)
theorem chartTrigger_true (extra : Bool) (d : ℕ) (r : E→X→Half×ℕ) (ls : ChartWord X E) :
    (chartTrigger extra d r ls).1=true ↔ extra=true ∨
      ∃i:Fin ls.length,(d:ℚ)/2≤|(r (ls.get i).1 (ls.get i).2.1).1.read-(r (ls.get i).1 (ls.get i).2.2).1.read| := by
  simp only [chartTrigger,Bool.or_eq_true,anyQ_iff,farFlag_true]
  apply or_congr_right
  constructor
  · rintro ⟨p,hp,H⟩
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hp
    exact ⟨i,by rwa [hi]⟩
  · rintro ⟨i,H⟩
    exact ⟨ls.get i,List.get_mem ..,H⟩
theorem chartTrigger_work (extra : Bool) (d w c : ℕ) (r : E→X→Half×ℕ)
    (W:∀e x,(r e x).1.cap≤w) (C:∀e x,(r e x).2≤c) (ls : ChartWord X E) :
    (chartTrigger extra d r ls).2≤ls.length*(farBill d w c+3)+2+3 := by
  exact Nat.add_le_add_right (anyQ_work _ _ (fun p=>farFlag_work d w c _ _ (W ..) (W ..) (C ..) (C ..)) ls) 3
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Bump.Exact Perturbation Stretch.Cone.Run Spread StaticMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem metadata_trigger_actual (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (R:∀e x,(r e x).1.read=w.feed e x) (ls:ChartWord (b.Points (X:=X)) b.Cells) (y:b.Points (X:=X)) :
    (chartTrigger y.isRight (20000*stepD (b:=b) (D:=D)) r ls).1=w.endOrGap y ls.parts := by
  apply Bool.eq_iff_iff.mpr
  rw [chartTrigger_true]
  simp only [endOrGap,Bool.or_eq_true,ChartWord.parts,Nat.cast_mul,Nat.cast_ofNat,R,feed]
  apply or_congr_right
  apply Iff.trans ?_ (@decide_eq_true_iff _ _).symm
  apply exists_congr
  intro i
  ring_nf
#print axioms metadata_trigger_actual
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
