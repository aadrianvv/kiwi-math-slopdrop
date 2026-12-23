import KiwiLean.R412.SearchPricePairJudge
import KiwiLean.R412.SearchStaticNatural
import KiwiLean.R412.SearchTerminalCuts
import KiwiLean.R412.SearchCircuitOps

/-! Fully charged rational maximum of the actual graph/subdivision
distance ratios. Numeric distances are polynomially bounded naturals;
their binary encoding is an explicit counter, and division/comparison
use the signed word kernels. No native unit-cost cross product. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Frame.Stored Routing.Diagram.Search.StaticMeter

def intTape (p : ℕ×ℕ) : Fraction×ℕ :=
  let v:=unaryBits p.1
  let q:=pack ⟨⟨false,v.1⟩,[true]⟩
  (q.1,p.2+v.2+q.2+3)

theorem intTape_spec (p : ℕ×ℕ) : CertifiedTape (intTape p).1 ∧
    (intTape p).1.read=(p.1:ℚ) := by
  refine ⟨certified_pack _,?_⟩
  change (pack _).1.read=_
  rw [pack_read]
  simp [Fraction.read,Signed.read,Rat.mkRat_eq_div,value,unaryBits_val]

def ratioTape (a b : ℕ×ℕ) : Fraction×ℕ :=
  let p:=intTape a
  let q:=intTape b
  let z:=quotQ p.1 q.1
  (z.1,p.2+q.2+z.2+3)

theorem ratioTape_spec (a b : ℕ×ℕ) : CertifiedTape (ratioTape a b).1 ∧
    (ratioTape a b).1.read=(ratio a.1 b.1).val := by
  have P:=intTape_spec a
  have Q:=intTape_spec b
  have R:=quotQ_read (intTape a).1 (intTape b).1
  exact ⟨R.2,by rw [show (ratioTape a b).1.read=(quotQ (intTape a).1 (intTape b).1).1.read from rfl,R.1,P.2,Q.2,ratio_val]⟩

variable {n v : ℕ}

def terminalRate (src : Fin v→Fin v→ℕ×ℕ) (dst : Fin n→Fin n→ℕ×ℕ) (f : Fin v→Fin n) :
    List (Fin v×Fin v)→(Bool×Fraction)×ℕ
  | []=>((true,zeroTape),2)
  | (x,y)::r=>
    let a:=src y x
    let b:=dst (f x) (f y)
    let p:=ratioTape b a
    let t:=terminalRate src dst f r
    let m:=maxTape p.1 t.1.2
    let q:=unaryLE a.1 b.1
    let test:=decide (f x=f y→x=y)
    ((test&&q.1&&t.1.1,m.1),a.2+b.2+p.2+t.2+m.2+q.2+4*(n+v+1))

theorem terminalRate_read (src : Fin v→Fin v→ℕ×ℕ) (dst : Fin n→Fin n→ℕ×ℕ) (f : Fin v→Fin n)
    (r : List (Fin v×Fin v)) :
    CertifiedTape (terminalRate src dst f r).1.2 ∧
    (terminalRate src dst f r).1.1=(rate src dst f r).1.pass ∧
    (terminalRate src dst f r).1.2.read=(rate src dst f r).1.high.val := by
  induction r with
  | nil=>exact ⟨show CertifiedTape zeroTape from certified_bits 0,rfl,by rw [show (terminalRate src dst f []).1.2=zeroTape from rfl,zeroTape_ok.1];norm_num [rate,Ratio.val]⟩
  | cons u r ih=>
    obtain ⟨x,y⟩:=u
    let a:=src y x
    let b:=dst (f x) (f y)
    let p:=ratioTape b a
    let t:=terminalRate src dst f r
    obtain ⟨C,E⟩:=ratioTape_spec b a
    refine ⟨maxTape_cert C ih.1,?_,?_⟩
    · change (decide (f x=f y→x=y)&&(unaryLE a.1 b.1).1&&t.1.1)=_
      rw [(unaryLE_val _ _).1,ih.2.1]
      apply Bool.eq_iff_iff.mpr
      simp only [rate,Bool.and_eq_true,decide_eq_true_eq,a,b]
    · change (maxTape p.1 t.1.2).1.read=_
      rw [maxTape_read C.1 ih.1.1,E,ih.2.2]
      exact (maximum_val (denom_pos ..) (rate_positive ..)).symm

#print axioms terminalRate_read
end KiwiLean.R412.BitWork
