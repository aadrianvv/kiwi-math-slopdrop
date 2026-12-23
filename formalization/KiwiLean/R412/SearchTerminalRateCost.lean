import KiwiLean.R412.SearchTerminalRate

/-! Charges for actual numerical ratio computation. The linear unary
conversion is polynomial because graph distances and allowed lengths
are bounded in magnitude; rational maxima never increase word widths. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter

def intTapeBill (B K : ℕ) := K+(1+B*(25*(B+3)+4))+invBill (B+1)+3

theorem intTape_work (p : ℕ×ℕ) (B K : ℕ) (hp : p.1≤B) (hk : p.2≤K) :
    (intTape p).1.width≤B+2 ∧ (intTape p).2≤ intTapeBill B K := by
  let v:=unaryBits p.1
  let q : Fraction:=⟨⟨false,v.1⟩,[true]⟩
  have H:=unaryBits_bounds p.1
  have V:v.1.length≤B+1:=H.1.trans (by omega)
  have L:q.width≤B+1:=max_le V (by change 1≤B+1;omega)
  have C:=pack_charge q (B+1) L
  have W:=(pack_window q).trans (Nat.add_le_add_right L 1)
  have U : v.2≤1+B*(25*(B+3)+4) := H.2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul hp (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp 3)) 4)) 1)
  refine ⟨W,?_⟩
  change p.2+v.2+(pack q).2+3≤_
  unfold intTapeBill;omega

def ratioTapeBill (B K : ℕ) := 2*intTapeBill B K+quotCap (B+2)+3

theorem ratioTape_work (a b : ℕ×ℕ) (B K : ℕ) (ha : a.1≤B) (hb : b.1≤B)
    (ca : a.2≤K) (cb : b.2≤K) :
    (ratioTape a b).1.width≤3*(B+3)+1 ∧ (ratioTape a b).2≤ratioTapeBill B K := by
  have A:=intTape_work a B K ha ca
  have B':=intTape_work b B K hb cb
  have H:=quotQ_cost A.1 B'.1
  refine ⟨H.1,?_⟩
  change (intTape a).2+(intTape b).2+(quotQ (intTape a).1 (intTape b).1).2+3≤_
  unfold ratioTapeBill;omega

def rateStepBill (n v B K : ℕ) :=
  2*K+ratioTapeBill B K+terminalCompareBill (3*(B+3)+1)+2+(2*B+1)+4*(n+v+1)

theorem terminalRate_work {n v : ℕ} (src : Fin v→Fin v→ℕ×ℕ) (dst : Fin n→Fin n→ℕ×ℕ)
    (f : Fin v→Fin n) (B K : ℕ) (hs : ∀ i j,(src i j).1≤B) (hd : ∀ i j,(dst i j).1≤B)
    (cs : ∀ i j,(src i j).2≤K) (cd : ∀ i j,(dst i j).2≤K) (r : List (Fin v×Fin v)) :
    (terminalRate src dst f r).1.2.width≤3*(B+3)+1 ∧
    (terminalRate src dst f r).2≤2+r.length*rateStepBill n v B K := by
  induction r with
  | nil=>simp [terminalRate,zeroTape_ok.2.2]
  | cons u r ih=>
    obtain ⟨x,y⟩:=u
    let a:=src y x
    let b:=dst (f x) (f y)
    let p:=ratioTape b a
    let t:=terminalRate src dst f r
    let W:=3*(B+3)+1
    have H:=ratioTape_work b a B K (hd ..) (hs ..) (cd ..) (cs ..)
    have ht : t.1.2.width≤W:=ih.1
    have hp : p.1.width≤W:=H.1
    have M : (maxTape p.1 t.1.2).1.width≤W := by
      unfold maxTape;dsimp only;split <;> first | exact hp | exact ht
    have C := leQ_work p.1 t.1.2 hp ht
    have ha : a.1≤B:=hs y x
    have D := (unaryLE_val a.1 b.1).2.trans (by omega : 2*a.1+1≤2*B+1)
    have ac : a.2≤K:=cs y x
    have bc : b.2≤K:=cd (f x) (f y)
    change (leQ p.1 t.1.2).2≤terminalCompareBill W at C
    refine ⟨M,?_⟩
    change a.2+b.2+p.2+t.2+(leQ p.1 t.1.2).2+2+(unaryLE a.1 b.1).2+4*(n+v+1)≤_
    have hc : p.2≤ratioTapeBill B K:=H.2
    have tc : t.2≤2+r.length*rateStepBill n v B K:=ih.2
    rw [List.length_cons,show (r.length+1)*rateStepBill n v B K=r.length*rateStepBill n v B K+rateStepBill n v B K from Nat.succ_mul ..]
    have step : rateStepBill n v B K=2*K+ratioTapeBill B K+terminalCompareBill W+2+(2*B+1)+4*(n+v+1) := rfl
    apply le_trans (b:=2+r.length*rateStepBill n v B K+(2*K+ratioTapeBill B K+terminalCompareBill W+2+(2*B+1)+4*(n+v+1)))
    · omega
    · rw [←step];omega

#print axioms terminalRate_work
end KiwiLean.R412.BitWork
