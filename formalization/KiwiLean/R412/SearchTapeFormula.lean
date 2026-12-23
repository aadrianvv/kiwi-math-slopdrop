import KiwiLean.R412.SearchTapeAffine
import KiwiLean.R412.SearchCircuitOps

/-! A fixed formula for a chart field is compiled into stored binary rational
operations. Literals are static words, not calls encoding a changing rational
number. The straight-line certificate bounds all intermediate widths and
charges every real input read, normalization, comparison and sign switch. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

inductive CellOp | plus | minus | times | divide | min | max

def CellOp.apply (o:CellOp) (a b:Fraction) : Fraction×ℕ :=
  match o with
  | .plus=>addQ a b
  | .minus=>let r:=minusQ a b;(r.1,r.2+2)
  | .times=>mulQ a b
  | .divide=>quotQ a b
  | .min=>lowQ a b
  | .max=>highQ a b

def CellOp.mean (o:CellOp) (a b:ℚ) : ℚ :=
  match o with
  | .plus=>a+b | .minus=>a-b | .times=>a*b | .divide=>a/b | .min=>Min.min a b | .max=>Max.max a b

def cellWidth (w : ℕ) := 3*(w+1)+2
def cellFee (w : ℕ) := qUnit w+quotCap w+cmpCap w+5

theorem CellOp.limits (o:CellOp) (a b:Fraction) (w:ℕ)
    (A:a.valid ∧ a.width≤w) (B:b.valid ∧ b.width≤w) :
    (o.apply a b).1.valid ∧ (o.apply a b).1.read=o.mean a.read b.read ∧
    (o.apply a b).1.width≤cellWidth w ∧ (o.apply a b).2≤cellFee w := by
  have C : w≤cellWidth w := by unfold cellWidth;omega
  have S : 3*w+2≤cellWidth w := by unfold cellWidth;omega
  have T : 3*w+1≤cellWidth w := by unfold cellWidth;omega
  have V : 3*(w+1)+1≤cellWidth w := by unfold cellWidth;omega
  have H : qUnit w+2≤cellFee w := by unfold cellFee;omega
  have J : cmpCap w≤cellFee w := by unfold cellFee;omega
  have K : quotCap w≤cellFee w := by unfold cellFee;omega
  cases o with
  | plus=>exact ⟨addQ_valid ..,addQ_read A.1 B.1,(raw_sum_width A.2 B.2).trans S,
      (addQ_work a b A.2 B.2).trans (by omega)⟩
  | minus=>exact ⟨addQ_valid ..,minusQ_read A.1 B.1,(raw_sum_width A.2 (show (flipQ b).width≤w from B.2)).trans S,
      (Nat.add_le_add_right (addQ_work a (flipQ b) A.2 B.2) 2).trans H⟩
  | times=>exact ⟨(certified_product ..).1,mulQ_read ..,(raw_prod_width A.2 B.2).trans T,
      (mulQ_work a b A.2 B.2).trans (by omega)⟩
  | divide=>obtain ⟨e,g⟩:=quotQ_read a b;obtain ⟨W,F⟩:=quotQ_cost A.2 B.2
            exact ⟨g.1,e,W.trans V,F.trans K⟩
  | min=>
    obtain ⟨e,h⟩:=lowQ_read A.1 B.1
    have H':=(select_cost A.2 B.2).1.trans J
    have V : (lowQ a b).1.valid := h.elim (fun t=>by rw [t];exact A.1) (fun t=>by rw [t];exact B.1)
    have W : (lowQ a b).1.width≤w := h.elim (fun t=>by rw [t];exact A.2) (fun t=>by rw [t];exact B.2)
    exact ⟨V,e,W.trans C,H'⟩
  | max=>
    obtain ⟨e,h⟩:=highQ_read A.1 B.1
    have H':=(select_cost A.2 B.2).2.trans J
    have V : (highQ a b).1.valid := h.elim (fun t=>by rw [t];exact A.1) (fun t=>by rw [t];exact B.1)
    have W : (highQ a b).1.width≤w := h.elim (fun t=>by rw [t];exact A.2) (fun t=>by rw [t];exact B.2)
    exact ⟨V,e,W.trans C,H'⟩

inductive CellExpr (α:Type) where
  | arg (i:α)
  | lit (q:ℚ)
  | op (o:CellOp) (a b:CellExpr α)

namespace CellExpr
variable {α:Type}
instance : Add (CellExpr α) := ⟨op .plus⟩
instance : Sub (CellExpr α) := ⟨op .minus⟩
instance : Mul (CellExpr α) := ⟨op .times⟩
instance : Div (CellExpr α) := ⟨op .divide⟩
instance (n:ℕ) : OfNat (CellExpr α) n := ⟨lit n⟩
def abs (a:CellExpr α) := op .max a (0-a)

def run (inputs:α→Fraction×ℕ) : CellExpr α→Fraction×ℕ
  | .arg i=>inputs i
  | .lit q=>let a:=bitsOf q;(a,2*a.width+3)
  | .op o a b=>let u:=run inputs a;let v:=run inputs b;let k:=o.apply u.1 v.1;(k.1,u.2+v.2+k.2+4)

def mean (inputs:α→ℚ) : CellExpr α→ℚ
  | .arg i=>inputs i
  | .lit q=>q
  | .op o a b=>o.mean (mean inputs a) (mean inputs b)

def limits (w k:ℕ) : CellExpr α→ℕ×ℕ
  | .arg _=>(w,k)
  | .lit q=>let s:=(bitsOf q).width;(s,2*s+3)
  | .op _ a b=>let u:=limits w k a;let v:=limits w k b;let z:=max u.1 v.1
               (cellWidth z,u.2+v.2+cellFee z+4)

theorem run_spec (p:CellExpr α) (input:α→Fraction×ℕ) (f:α→ℚ) (w k:ℕ)
    (H:∀i,(input i).1.valid ∧ (input i).1.read=f i ∧ (input i).1.width≤w ∧ (input i).2≤k) :
    (run input p).1.valid ∧ (run input p).1.read=mean f p ∧ (run input p).1.width≤(limits w k p).1 ∧
      (run input p).2≤(limits w k p).2 := by
  induction p with
  | arg i=>exact H i
  | lit q=>exact ⟨bitsOf_valid _,bitsOf_read _,le_rfl,le_rfl⟩
  | op o a b A B=>
    let u:=limits w k a;let v:=limits w k b
    obtain ⟨V,E,W,K⟩:=o.limits (run input a).1 (run input b).1 (max u.1 v.1)
      ⟨A.1,A.2.2.1.trans (le_max_left ..)⟩ ⟨B.1,B.2.2.1.trans (le_max_right ..)⟩
    exact ⟨V,E.trans (congrArg₂ o.mean A.2.1 B.2.1),W,
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add A.2.2.2 B.2.2.2) K) 4⟩
end CellExpr

#print axioms CellOp.limits
#print axioms CellExpr.run_spec
end KiwiLean.R412.BitWork
