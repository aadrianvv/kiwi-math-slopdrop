import KiwiLean.R412.SearchStaticRhsNames
import KiwiLean.R412.SearchStaticNatural
import KiwiLean.R412.SearchSignedWords
/-! Compute actual signed numerator and positive denominator tapes for the
seven RHS forms; no gcd/reduction is required by this wire format. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork
structure WireQ where
  top:Signed
  den:Word
def WireQ.read (q:WireQ) : ℚ := (q.top.read:ℚ)/(value q.den:ℚ)
def WireQ.valid (q:WireQ) : Prop := 0<value q.den
def posWire (a b:Word) : WireQ := ⟨⟨false,a⟩,b⟩
def productTape : List Word→Word×ℕ
  | [] => ([true],1)
  | a::as => let z:=productTape as;let p:=times z.1 a;(p.1,z.2+p.2+4)
theorem productTape_val (l:List Word) : value (productTape l).1=(l.map value).prod := by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp only [productTape,times_value,ih,List.map_cons,List.prod_cons,mul_comm]
def productTick (k w:ℕ) := 1+w*(100*((1+2*k*w)+w+2))+4
theorem productTape_bounds (l:List Word) (w:ℕ) (H:∀a∈l,a.length≤w) :
    (productTape l).1.length≤1+2*l.length*w ∧ (productTape l).2≤1+l.length*productTick l.length w := by
  induction l with
  | nil=>simp [productTape]
  | cons a l ih=>
    have h:=ih (fun z hz=>H _ (List.mem_cons_of_mem _ hz));have A:=H a List.mem_cons_self
    have t:=times_size (productTape l).1 a
    have M:productTick l.length w≤productTick (l.length+1) w:=by unfold productTick;gcongr;omega
    have P:l.length*productTick l.length w≤l.length*productTick (l.length+1) w:=Nat.mul_le_mul_left _ M
    have step:(times (productTape l).1 a).2+4≤productTick (l.length+1) w:=by
      apply (Nat.add_le_add_right t.2 4).trans;unfold productTick
      gcongr;exact h.1.trans (by gcongr;omega)
    change (times (productTape l).1 a).1.length≤1+2*(l.length+1)*w ∧
      (productTape l).2+(times (productTape l).1 a).2+4≤1+(l.length+1)*productTick (l.length+1) w
    constructor
    · calc _ ≤ (1+2*l.length*w)+2*w := t.1.trans (Nat.add_le_add h.1 (Nat.mul_le_mul_left 2 A))
           _ = _ := by ring
    · rw [Nat.succ_mul l.length (productTick (l.length+1) w)];omega
def tagTwo:Word:=[false,true]
def tagFour:Word:=[false,false,true]
def tagTen:Word:=[false,true,false,true]
def makeRHS (K den len:Word) (scale:ℕ→Word×ℕ) : RHS→WireQ×ℕ
  | .zero=>(posWire [] [true],4)
  | .one=>(posWire [true] [true],5)
  | .two=>(posWire tagTwo [true],6)
  | .inv j=>let s:=scale j;(posWire [true] s.1,s.2+s.1.length+5)
  | .mass j=>
    let s:=scale j;let p:=productTape [den,tagTen,K,s.1];let d:=difference p.1 len
    (⟨d.1,[true]⟩,s.2+p.2+d.2+8)
  | .diam i j=>
    let s:=scale i;let t:=scale j;let p:=productTape [den,tagFour,K,s.1]
    (posWire p.1 t.1,s.2+t.2+p.2+t.1.length+8)
  | .swing=>
    let p:=productTape [den,tagTwo,K];(posWire p.1 [true],p.2+5)
theorem makeRHS_val (K den len:Word) (scale:ℕ→Word×ℕ) (r:RHS) :
    (makeRHS K den len scale r).1.read=r.read (value K:ℚ) (fun j=>(value (scale j).1:ℚ)) (value den) (value len) := by
  cases r <;> simp only [makeRHS,WireQ.read,posWire,difference_value]
  all_goals simp only [Signed.read,Bool.false_eq_true,ite_false,productTape_val,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Int.cast_sub,Int.cast_natCast,Nat.cast_mul,RHS.read]
  all_goals norm_num [tagTwo,tagFour,tagTen,value]
  all_goals ring_nf
  all_goals exact Or.inl trivial
theorem makeRHS_valid (K den len:Word) (scale:ℕ→Word×ℕ) (S:∀j,0<value (scale j).1) (r:RHS) :
    (makeRHS K den len scale r).1.valid := by
  cases r <;> first | exact S _ | change 0<value [true];decide
def rhsTicks (w c:ℕ) := 2*c+(1+4*productTick 4 w)+65*((1+8*w)+w+1)+w+12
theorem makeRHS_work (K den len:Word) (scale:ℕ→Word×ℕ) (w c:ℕ)
    (h4:4≤w) (hK:K.length≤w) (hd:den.length≤w) (hl:len.length≤w)
    (H:∀j,(scale j).1.length≤w ∧ (scale j).2≤c) (r:RHS) : (makeRHS K den len scale r).2≤rhsTicks w c := by
  have P (as:List Word) (n:as.length≤4) (q:∀x∈as,x.length≤w) :
      (productTape as).1.length≤1+8*w ∧ (productTape as).2≤1+4*productTick 4 w := by
    obtain ⟨u,v⟩:=productTape_bounds as w q
    constructor
    · exact u.trans (Nat.add_le_add_left (Nat.mul_le_mul_right w (by omega)) 1)
    · apply v.trans;unfold productTick;gcongr
  cases r with
  | zero=>change 4≤_;unfold rhsTicks;omega
  | one=>change 5≤_;unfold rhsTicks;omega
  | two=>change 6≤_;unfold rhsTicks;omega
  | inv j=>have H:=H j;change (scale j).2+(scale j).1.length+5≤_;unfold rhsTicks;omega
  | mass j=>
    let l:List Word:=[den,tagTen,K,(scale j).1]
    have V:=P l (by simp [l]) (by intro x hx;simp [l] at hx;rcases hx with rfl|rfl|rfl|rfl;exact hd;exact h4;exact hK;exact (H j).1)
    have D:=difference_limits (productTape l).1 len;have H:=H j
    change (scale j).2+(productTape l).2+(difference (productTape l).1 len).2+8≤_;unfold rhsTicks;omega
  | diam i j=>
    let l:List Word:=[den,tagFour,K,(scale i).1]
    have V:=P l (by simp [l]) (by intro x hx;simp [l] at hx;rcases hx with rfl|rfl|rfl|rfl;exact hd;exact (by change 3≤_;omega);exact hK;exact (H i).1)
    have I:=H i;have J:=H j;change (scale i).2+(scale j).2+(productTape l).2+(scale j).1.length+8≤_;unfold rhsTicks;omega
  | swing=>
    let l:List Word:=[den,tagTwo,K]
    have V:=P l (by simp [l]) (by intro x hx;simp [l] at hx;rcases hx with rfl|rfl|rfl;exact hd;exact (by change 2≤_;omega);exact hK)
    change (productTape l).2+5≤_;unfold rhsTicks;omega
#print axioms makeRHS_val
#print axioms makeRHS_valid
#print axioms makeRHS_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
