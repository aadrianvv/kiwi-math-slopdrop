import KiwiLean.R412.SearchMetadataWireCount
import KiwiLean.R412.SearchStaticNatural
import KiwiLean.R412.SearchForestBinaryBank
import KiwiLean.R412.SearchStaticTollAlgebra
import KiwiLean.R412.PathCertificate
/-! Compute the actual adaptive cut allowance as a binary register. The
matrix loader has unary list counters, so first emit their little-endian
words, use a carry adder and schoolbook multiplication, then decode the
result for the typed finite clock-index range. Every read/write is billed. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
def cutWords (levels vertices:ℕ) : Word×ℕ :=
  let n:=unaryBits levels;let x:=unaryBits vertices
  let k:=plus n.1 [true];let d:=times k.1 x.1;let r:=plus [true] d.1
  (r.1,n.2+x.2+k.2+d.2+r.2+9)
theorem cutWords_value (N v:ℕ) : value (cutWords N v).1=cutBound N v := by
  simp only [cutWords,cutBound,plus_value,times_value,unaryBits_val,show value [true]=1 from rfl]
def cutWordLength (u:ℕ) := (u+2)+2*(u+1)+1
def cutWordBill (u:ℕ) :=
  let e:=1+u*(25*(u+3)+4);let d:=(u+2)+2*(u+1)
  e+e+25*((u+1)+1+1)+(1+(u+1)*(100*((u+2)+(u+1)+2)))+25*(1+d+1)+9
theorem cutWords_priced (N v u:ℕ) (hN:N≤u) (hv:v≤u) :
    (cutWords N v).1.length≤cutWordLength u ∧ (cutWords N v).2≤cutWordBill u := by
  let n:=unaryBits N;let x:=unaryBits v;let k:=plus n.1 [true];let d:=times k.1 x.1
  have B (z:ℕ) (hz:z≤u): (unaryBits z).1.length≤u+1 ∧ (unaryBits z).2≤1+u*(25*(u+3)+4):=by
    obtain ⟨L,F⟩:=unaryBits_bounds z
    exact ⟨L.trans (Nat.add_le_add_right hz 1),F.trans (by gcongr)⟩
  have nn:=B N hN;have xx:=B v hv
  change n.1.length≤_ ∧ n.2≤_ at nn
  change x.1.length≤_ ∧ x.2≤_ at xx
  have ka:=plus_size n.1 [true]
  change k.1.length=max n.1.length 1+1 ∧ k.2≤25*(n.1.length+1+1) at ka
  have kl:k.1.length≤u+2:=by omega
  have kf:k.2≤25*((u+1)+1+1):=ka.2.trans (by gcongr;exact nn.1)
  have D:=times_size k.1 x.1
  have dl:d.1.length≤(u+2)+2*(u+1):=D.1.trans (Nat.add_le_add kl (Nat.mul_le_mul_left 2 xx.1))
  have df:d.2≤1+(u+1)*(100*((u+2)+(u+1)+2)):=D.2.trans (by gcongr <;> exact xx.1)
  have R:=plus_size [true] d.1
  change (plus [true] d.1).1.length=max 1 d.1.length+1 ∧ (plus [true] d.1).2≤25*(1+d.1.length+1) at R
  have rf:(plus [true] d.1).2≤25*(1+((u+2)+2*(u+1))+1):=R.2.trans (by gcongr)
  constructor
  · change (plus [true] d.1).1.length≤(u+2)+2*(u+1)+1;omega
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add nn.2 xx.2) kf) df) rf) 9
def binaryCut (N v:ℕ):ℕ×ℕ:=
  let r:=cutWords N v;let a:=repeatBits () r.1;let c:=wireLength a.1
  (c.1,r.2+a.2+c.2*(c.1+2)+6)
theorem binaryCut_exact (N v:ℕ) : (binaryCut N v).1=cutBound N v := by
  simp only [binaryCut,(wireLength_eq _).1,repeatBits_val,List.length_replicate,cutWords_value]
def binaryCutBill (u:ℕ) :=
  let A:=1+(u+1)*u
  cutWordBill u+(1+cutWordLength u*(2*A+4))+(3*A+1)*(A+2)+6
theorem binaryCut_fee (N v u:ℕ) (hN:N≤u) (hv:v≤u) : (binaryCut N v).2≤binaryCutBill u := by
  let A:=cutBound N v;let r:=cutWords N v;let a:=repeatBits () r.1
  have ca:A≤1+(u+1)*u:=by dsimp only [A,cutBound];gcongr
  have B:=cutWords_priced N v u hN hv
  have R:=repeatBits_work () r.1;rw [show value r.1=A from cutWords_value ..] at R
  have F:a.2≤1+cutWordLength u*(2*(1+(u+1)*u)+4):=R.trans (by gcongr;exact B.1)
  have L:a.1.length=A:=by rw [show a.1=List.replicate (value r.1) () from repeatBits_val ..,List.length_replicate,cutWords_value]
  change r.2+a.2+(wireLength a.1).2*((wireLength a.1).1+2)+6≤_
  rw [(wireLength_eq _).1,(wireLength_eq _).2,L]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add B.2 F) (by gcongr : (3*A+1)*(A+2)≤(3*(1+(u+1)*u)+1)*((1+(u+1)*u)+2))) 6
theorem binaryCut_growth : VisitGrowth id binaryCutBill := by
  let n:=Growing.source (id:ℕ→ℕ);let e:=1+n*(25*(n+3)+4);let d:=(n+2)+2*(n+1)
  let a:=1+(n+1)*n;let w:=e+e+25*((n+1)+1+1)+(1+(n+1)*(100*((n+2)+(n+1)+2)))+25*(1+d+1)+9
  exact (w+(1+(d+1)*(2*a+4))+(3*a+1)*(a+2)+6).bound
#print axioms cutWords_value
#print axioms binaryCut_exact
#print axioms binaryCut_fee
#print axioms binaryCut_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

