import KiwiLean.R412.SearchStaticWalk
import KiwiLean.R412.SearchStaticNatural
/-! Stored twice-coordinates as a difference of two natural counters.
All order and gap tests are literal unary scans; the rational-valued
reader is a specification only. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter
structure Half where
  pos:ℕ
  neg:ℕ
def Half.read (a:Half) : ℚ := ((a.pos:ℚ)-a.neg)/2
def Half.zero:Half:=⟨0,0⟩
def Half.cap (a:Half) := max a.pos a.neg
def halfLE (a b:Half) :=
  let u:=unaryAdd a.pos b.neg;let v:=unaryAdd b.pos a.neg;let s:=unaryLE u.1 v.1
  (s.1,u.2+v.2+s.2+5)
theorem halfLE_val (a b:Half) : (halfLE a b).1=true ↔ a.read≤b.read := by
  simp only [halfLE,(unaryLE_val ..).1,(unaryAdd_val ..).1,decide_eq_true_iff,Half.read]
  constructor
  · intro H
    have h:(a.pos:ℚ)+b.neg≤b.pos+a.neg:=by exact_mod_cast H
    linarith
  · intro h
    have H:(a.pos:ℚ)+b.neg≤b.pos+a.neg:=by linarith
    exact_mod_cast H
theorem halfLE_work (a b:Half) (w:ℕ) (ha:a.cap≤w) (hb:b.cap≤w) : (halfLE a b).2≤8*w+8 := by
  have P:=max_le_iff.mp ha;have Q:=max_le_iff.mp hb
  have H:=(unaryLE_val (unaryAdd a.pos b.neg).1 (unaryAdd b.pos a.neg).1).2
  rw [(unaryAdd_val ..).1] at H;change (unaryAdd a.pos b.neg).2+(unaryAdd b.pos a.neg).2+(unaryLE _ _).2+5≤_
  rw [(unaryAdd_val ..).2,(unaryAdd_val ..).2]
  simp only [(unaryAdd_val ..).1] at H ⊢
  omega
def shift (a:Half) (t:ℕ) :=
  let u:=unaryAdd t a.pos;((⟨u.1,a.neg⟩:Half),u.2+4)
theorem shift_read (a:Half) (t:ℕ) : (shift a t).1.read=a.read+(t:ℚ)/2 := by
  simp only [shift,Half.read,(unaryAdd_val ..).1,Nat.cast_add];ring
theorem shift_bounds (a:Half) (t:ℕ) : (shift a t).1.cap≤a.cap+t ∧ (shift a t).2=2*t+5 := by
  change max (unaryAdd t a.pos).1 a.neg≤max a.pos a.neg+t ∧ (unaryAdd t a.pos).2+4=2*t+5
  rw [(unaryAdd_val ..).1,(unaryAdd_val ..).2]
  have A:=le_max_left a.pos a.neg;have B:=le_max_right a.pos a.neg
  exact ⟨max_le (by omega) (by omega),by omega⟩
variable {X:Type} [DecidableEq X] [Fintype X]
def railHalf (a:Rail X) (left right x:X) :=
  let v:=signedTwice a left left x;let u:=signedTwice a left left right;let w:=signedTwice a left right x
  let t:=unaryAdd v.1 u.1
  ((⟨t.1,w.1⟩:Half),v.2+u.2+w.2+t.2+6)
theorem railHalf_read (e:EdgeQ X) (c:ℕ) (xs:List X) (H:∀u,u∈xs) (p:X→Bool×ℕ) (r:ℕ) (o v x:X) :
    let a:=(buildRail e c xs p r).1;let d:=haloTable (edgeVal e) a.mask r o
    (railHalf a o v x).1.read=((d o x:ℚ)+d o v-d v x)/2 := by
  simp only [railHalf,Half.read,(unaryAdd_val ..).1,Nat.cast_add,signedTwice_spec e c xs H p r]
theorem railHalf_bounds (e:EdgeQ X) (c:ℕ) (xs:List X) (H:∀u,u∈xs) (p:X→Bool×ℕ) (r:ℕ) (o v x:X) :
    let a:=(buildRail e c xs p r).1;let m:=Fintype.card X
    (railHalf a o v x).1.cap≤2*m ∧ (railHalf a o v x).2≤3*(xs.length^2+2*m+6)+(2*m+1)+6 := by
  let a:=(buildRail e c xs p r).1;let m:=Fintype.card X
  have U (i j:X) : (signedTwice a o i j).1≤m := by
    rw [show (signedTwice a o i j).1=haloTable (edgeVal e) a.mask r o i j from signedTwice_spec e c xs H p r o i j]
    apply rank_cap
  have V (i j:X) : (signedTwice a o i j).2≤xs.length^2+2*m+6:=by
    have B:=signedTwice_work a o i j;rw [show a.desk.length=xs.length^2 from buildRail_size ..] at B;exact B
  have U1:=U o x;have U2:=U o v;have U3:=U v x;have V1:=V o x;have V2:=V o v;have V3:=V v x
  let z:=signedTwice a o o x;let u:=signedTwice a o o v;let w:=signedTwice a o v x
  change max (unaryAdd z.1 u.1).1 w.1≤2*m ∧ z.2+u.2+w.2+(unaryAdd z.1 u.1).2+6≤3*(xs.length^2+2*m+6)+(2*m+1)+6
  rw [(unaryAdd_val ..).1,(unaryAdd_val ..).2]
  change z.1≤m at U1;change u.1≤m at U2;change w.1≤m at U3
  change z.2≤_ at V1;change u.2≤_ at V2;change w.2≤_ at V3
  constructor <;> omega
#print axioms halfLE_val
#print axioms railHalf_read
#print axioms railHalf_bounds
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
