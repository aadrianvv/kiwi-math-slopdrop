import KiwiLean.R412.SearchStaticLog
import KiwiLean.R412.ScaleTable
/-! Charged unary arithmetic circuits with polynomial values and actual work.
The scale ceiling-log, and even the variable source exponent in the LP scale
entry, are computed on tapes, not oracle operations. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
variable {A:Type} {s:A→ℕ}
abbrev UCalc (A:Type) := A→ℕ×ℕ
def Metered (s:A→ℕ) (u:UCalc A) := VisitGrowth s (fun a=>(u a).1) ∧ VisitGrowth s (fun a=>(u a).2)
def lit (k:ℕ) : UCalc A := fun _=>(k,k+1)
def copyU (u:A→ℕ) : UCalc A:=fun a=>(u a,u a+1)
def op2 (f:ℕ→ℕ→ℕ×ℕ) (a b:UCalc A) : UCalc A :=
  fun x=>let z:=a x;let v:=b x;let d:=f z.1 v.1;(d.1,z.2+v.2+d.2+4)
theorem lit_ok (k:ℕ) : Metered s (lit k) := ⟨VisitGrowth.const _,VisitGrowth.const _⟩
theorem copyU_ok {v:A→ℕ} (H:VisitGrowth s v) : Metered s (copyU v) := ⟨H,H.succ⟩
theorem plus_ok {a b:UCalc A} (ha:Metered s a) (hb:Metered s b) : Metered s (op2 unaryAdd a b) := by
  constructor
  · exact (ha.1.add hb.1).mono (fun x=>(unaryAdd_val ..).1.le)
  · exact (((ha.2.add hb.2).add (((VisitGrowth.const 2).mul ha.1).succ)).add (VisitGrowth.const 4)).mono
      (fun x=>by dsimp only [op2];rw [(unaryAdd_val ..).2])
theorem times_ok {a b:UCalc A} (ha:Metered s a) (hb:Metered s b) : Metered s (op2 unaryMul a b) := by
  constructor
  · exact (ha.1.mul hb.1).mono (fun x=>(unaryMul_val ..).1.le)
  · exact (((ha.2.add hb.2).add ((VisitGrowth.const 1).add (hb.1.mul (((VisitGrowth.const 2).mul ha.1).add (VisitGrowth.const 4))))).add (VisitGrowth.const 4)).mono
      (fun x=>by dsimp only [op2];rw [(unaryMul_val ..).2])
theorem log_ok {a b:UCalc A} (ha:Metered s a) (hb:Metered s b) : Metered s (op2 ceilingLog a b) := by
  constructor
  · exact (hb.1.clog (fun x=>(a x).1)).mono (fun x=>(ceilingLog_val ..).le)
  · let k:=fun c:ℕ=>VisitGrowth.const (r:=s) c
    have t:=(((((k 2).mul hb.1).add (k 1)).add ((k 1).add (hb.1.mul (((k 2).mul ha.1).add (k 4))))).add (k 7))
    have L:=(((((k 2).mul ha.1).add (k 1)).add ((((k 2).mul hb.1).add (k 4)).add (hb.1.mul t))).add (k 4))
    exact (((ha.2.add hb.2).add L).add (k 4)).mono (fun x=>
      Nat.add_le_add_right (Nat.add_le_add_left (ceilingLog_work (a x).1 (b x).1) _) _)
theorem sub_ok {a b:UCalc A} (ha:Metered s a) (hb:Metered s b) : Metered s (op2 unarySub a b) := by
  constructor
  · exact ha.1.mono (fun x=>((unarySub_val ..).1.le.trans (Nat.sub_le ..)))
  · exact (((ha.2.add hb.2).add (((VisitGrowth.const 2).mul hb.1).succ)).add (VisitGrowth.const 4)).mono
      (fun x=>Nat.add_le_add_right (Nat.add_le_add_left ((unarySub_val (a x).1 (b x).1).2) _) _)
theorem pow_ok {a b:UCalc A} (ha:Metered s a) (hb:Metered s b) (M:A→ℕ) (HM:VisitGrowth s M)
    (bounds:∀x j,j≤(b x).1→(a x).1^j≤M x) : Metered s (op2 unaryPow a b) := by
  constructor
  · exact HM.mono (fun x=>(unaryPow_val ..).le.trans (bounds x _ le_rfl))
  · let k:=fun c:ℕ=>VisitGrowth.const (r:=s) c
    have L:=(k 1).add (hb.1.mul ((HM.mul (((k 2).mul ha.1).add (k 4))).add (k 4)))
    exact (((ha.2.add hb.2).add L).add (k 4)).mono (fun x=>
      Nat.add_le_add_right (Nat.add_le_add_left (unaryPow_work (a x).1 (b x).1 (M x) (bounds x)) _) _)
theorem power_const_ok {a:UCalc A} (ha:Metered s a) (j:ℕ) : Metered s (op2 unaryPow a (lit j)) := by
  apply pow_ok ha (lit_ok j) (fun x=>((a x).1+1)^j) (ha.1.succ.pow j)
  intro x i hi;exact (Nat.pow_le_pow_left (Nat.le_succ _) i).trans (Nat.pow_le_pow_right (by omega) hi)
def scaleTower (b:ℕ) (n:UCalc A) :=
  let twice:=op2 unaryMul (lit 2) n;let dep:=op2 unaryMul (lit ((b+1)^2)) (op2 ceilingLog (lit 2) twice)
  let width:=op2 unaryMul (lit 4096) dep
  op2 unaryPow (op2 unaryMul (lit 100000000) width) (lit 12)
def scaleLast (b:ℕ) (n:UCalc A) := op2 ceilingLog (scaleTower b n) (op2 unaryPow n (lit 2))
def scaleEntry (b:ℕ) (n j:UCalc A) := op2 unaryPow (scaleTower b n) (op2 unarySub (scaleLast b n) j)
theorem scaleTower_val (b:ℕ) (n:UCalc A) (x:A) : (scaleTower b n x).1=ScaleTable.base (n x).1 b := by
  simp only [scaleTower,op2,lit,ScaleTable.base,ScaleTable.width,ScaleTable.depth,unaryPow_val,(unaryMul_val ..).1,ceilingLog_val]
theorem scaleLast_val (b:ℕ) (n:UCalc A) (x:A) : (scaleLast b n x).1=ScaleTable.last (n x).1 b := by
  simp only [scaleLast,op2,lit,ScaleTable.last,unaryPow_val,ceilingLog_val,scaleTower_val]
theorem scaleEntry_val (b:ℕ) (n j:UCalc A) (x:A) : ((scaleEntry b n j x).1:ℚ)=ScaleTable.entry (n x).1 b (j x).1 := by
  simp only [scaleEntry,ScaleTable.entry,op2,unaryPow_val,(unarySub_val ..).1,scaleLast_val,scaleTower_val,Nat.cast_pow]
theorem tower_ok {n:UCalc A} (h:Metered s n) (b:ℕ) : Metered s (scaleTower b n) :=
  power_const_ok (times_ok (lit_ok _) (times_ok (lit_ok _) (times_ok (lit_ok _) (log_ok (lit_ok _) (times_ok (lit_ok _) h))))) 12
theorem last_ok {n:UCalc A} (h:Metered s n) (b:ℕ) : Metered s (scaleLast b n) :=
  log_ok (tower_ok h b) (power_const_ok h 2)
theorem power_clog_cap {b t:ℕ} (hb:1<b) : b^Nat.clog b t≤b*(t+1) := by
  by_cases H:1<t
  · have P:=Nat.pow_pred_clog_lt_self hb H;have K:=Nat.clog_pos hb H
    rcases E:Nat.clog b t with _|k
    · omega
    rw [E] at P;simp only [Nat.pred_succ] at P;rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left b (by omega)
  · have ht:t≤b^0:=by simpa using le_of_not_gt H
    have c:Nat.clog b t=0:=Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow ht)
    rw [c,pow_zero];exact Nat.mul_pos (by omega) (Nat.succ_pos _)
set_option maxHeartbeats 650000 in
theorem entry_ok {n j:UCalc A} (hn:Metered s n) (hj:Metered s j) (b:ℕ) (positive:∀x,0<(n x).1) :
    Metered s (scaleEntry b n j) := by
  unfold scaleEntry
  apply pow_ok (a:=scaleTower b n) (b:=op2 unarySub (scaleLast b n) j) (tower_ok hn b) (sub_ok (last_ok hn b) hj) (fun x=>(scaleTower b n x).1*((n x).1^2+1)) ((tower_ok hn b).1.mul ((hn.1.pow 2).succ))
  intro x i hi
  change i≤(unarySub (scaleLast b n x).1 (j x).1).1 at hi
  rw [(unarySub_val ..).1,scaleLast_val] at hi
  rw [scaleTower_val]
  have B:=ScaleTable.base_pos b (positive x)
  exact (Nat.pow_le_pow_right B.le (hi.trans (Nat.sub_le ..))).trans (power_clog_cap B)
#print axioms scaleEntry_val
#print axioms entry_ok
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
