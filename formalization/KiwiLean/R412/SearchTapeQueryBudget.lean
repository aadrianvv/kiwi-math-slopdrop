import KiwiLean.R412.SearchTapeSignalFields
import KiwiLean.R412.SearchTapeFormulaGrowth

/-! A cumulative width/read bound for actual word queries. Unlike an
abstract cost oracle, every closure below is proved for the existing
concrete bit-level operation, its stored numerator/denominator and fee. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
namespace KiwiLean.R412.BitWork
structure QueryCap where
  width:ℕ
  fee:ℕ

def QueryCap.Holds (c:QueryCap) (x:QRead):Prop:=x.1.valid ∧ x.1.width≤c.width ∧ x.2≤c.fee
def QueryCap.join (a b:QueryCap):QueryCap:=⟨a.width+b.width,a.fee+b.fee⟩
def QueryCap.serial (a b:QueryCap):QueryCap:=
  ⟨cellWidth (a.width+b.width),a.fee+b.fee+cellFee (a.width+b.width)+4⟩
def QueryCap.literal (n:ℕ):QueryCap:=⟨(bitsOf n).width,2*(bitsOf n).width+3⟩
def QueryCap.nat (n:ℕ):QueryCap:=⟨n+2,32*(n+2)^2+(n+1)+3⟩
def QueryCap.toll (n:ℕ) (a:QueryCap):QueryCap:=⟨a.width,n+a.fee+4⟩

theorem QueryCap.op {a b:QueryCap} {x y:QRead} (L:a.Holds x) (R:b.Holds y) (o:CellOp) :
    (a.serial b).Holds (bookOp o x y) := by
  let w:=a.width+b.width
  have C:=o.limits x.1 y.1 w ⟨L.1,L.2.1.trans (Nat.le_add_right ..)⟩ ⟨R.1,R.2.1.trans (Nat.le_add_left ..)⟩
  exact ⟨C.1,C.2.2.1,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add L.2.2 R.2.2) C.2.2.2) 4⟩
theorem QueryCap.lit_read (n:ℕ):(literal n).Holds (bookNat n):=⟨bitsOf_valid _,le_rfl,le_rfl⟩
theorem QueryCap.nat_read (n:ℕ):(nat n).Holds (textNat n):=⟨(textNat_read n).1,(textNat_read n).2.2⟩
theorem QueryCap.extra {a:QueryCap} {x:QRead} (A:a.Holds x) {n k:ℕ} (H:n≤k) :
    (toll k a).Holds (x.1,n+x.2+4):=⟨A.1,A.2.1,Nat.add_le_add_right (Nat.add_le_add H A.2.2) 4⟩
def QueryCap.collect (L:ℕ) (a:QueryCap):QueryCap:=⟨sumCap L a.width,sumVisit L a.width a.fee⟩
theorem QueryCap.sum {α:Type} {a:QueryCap} (l:List α) (f:α→QRead) (F:∀x∈l,a.Holds (f x)) :
    (collect l.length a).Holds (sumValues f l) := by
  have h:=sumValues_spec f l a.width a.fee F
  exact ⟨(sumValues_checked f l (fun x hx=>(F x hx).1)).1.1,h.2⟩

def QueryCap.Grows {α:Type} (size:α→ℕ) (a:α→QueryCap):Prop:=
  Growth size (fun i=>(a i).width) ∧ Growth size (fun i=>(a i).fee)
namespace QueryCap.Grows
variable {α:Type} {n:α→ℕ} {a b:α→QueryCap} {L:α→ℕ}
theorem fixed (c:QueryCap):QueryCap.Grows n (fun _=>c):=⟨Growth.const _,Growth.const _⟩
theorem natIn (H:Growth n L): QueryCap.Grows n (fun i=>QueryCap.nat (L i)):=by
  constructor <;> dsimp only [QueryCap.nat]
  all_goals repeat' first | assumption | apply Growth.const | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem op (A:QueryCap.Grows n a) (B:QueryCap.Grows n b):QueryCap.Grows n (fun i=>(a i).serial (b i)):=by
  have w:=A.1.add B.1
  have k:=A.2.add B.2
  constructor <;> dsimp only [QueryCap.serial,cellWidth,cellFee,cmpCap,quotCap,qUnit,invBill]
  all_goals repeat' first | assumption | apply Growth.const | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem toll (H:Growth n L) (A:QueryCap.Grows n a): QueryCap.Grows n (fun i=>QueryCap.toll (L i) (a i)):=
  ⟨A.1,((H.add A.2).add (Growth.const 4))⟩
theorem collect (H:Growth n L) (A:QueryCap.Grows n a): QueryCap.Grows n (fun i=>QueryCap.collect (L i) (a i)):=by
  rcases A with ⟨W,K⟩
  constructor <;> dsimp only [QueryCap.collect,sumVisit,sumCap,qUnit]
  all_goals repeat' first | assumption | apply Growth.const | apply Growth.add | apply Growth.mul | apply Growth.pow
end QueryCap.Grows
#print axioms QueryCap.op
#print axioms QueryCap.sum
#print axioms QueryCap.Grows.op
end KiwiLean.R412.BitWork
