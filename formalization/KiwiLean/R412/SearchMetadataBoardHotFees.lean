import KiwiLean.R412.SearchMetadataBoardEvaluator
/-! Final per-query charges, including clipping arbitrary natural indices
and emitting the entire ordered direction vector (none plus every
clock level). No max/min is taken for free. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork Bump.Exact ForestMeter StaticMeter
variable {X L E:Type} {N:ℕ}
def terminalRead (get:X→X→Records X L E×ℕ) (N k:ℕ) (d:Option (Fin (N+1))→E→X→X→Fraction×ℕ)
    (b:Fraction×ℕ) (old:X→X→Fraction×ℕ) (x y:X) :=
  let v:=directions N k;let r:=jointRead get v.1 d b old x y
  (r.1,v.2+r.2+3)
def clippedBill (N cost:ℕ):=2*(N+1)+1+cost+4
def emitDirectionFee (N k:ℕ):=8*(N+2)^2*(k+1)+(4*(N+1)+1)*(k+1)+4
theorem profileHot_fee (get:X→X→Records X L E×ℕ) (d:Fin (N+1)→E→X→X→Fraction×ℕ) (b:Fraction×ℕ)
    (s k w c:ℕ) (G:Fits get s k) (x y:X) (j:ℕ)
    (V:∀i e x y,(d i e x y).1.valid ∧ (d i e x y).1.width≤w ∧ (d i e x y).2≤c)
    (B:b.1.width≤w) (C:b.2≤c):
    let f:=atLevel N j (fun i=>profileRead get (d i) b x y) zeroTape
    f.1.valid ∧ f.1.width≤boardWidth s w ∧ f.2≤clippedBill N (k+routeFee s w c+3) := by
  let f:=fun i=>profileRead get (d i) b x y
  have P (i:Fin (N+1)):=profileRead_fee get (d i) b s k w c G x y (V i) B C
  have U: (atLevel N j f zeroTape).1.valid ∧ (atLevel N j f zeroTape).1.width≤boardWidth s w:=by
    rw [atLevel_val];split
    next hi=>exact ⟨(P _).1,(P _).2.1⟩
    next _=>exact ⟨(certified_bits 0).1,(show zeroTape.width≤1 by decide).trans (by unfold boardWidth;omega)⟩
  exact ⟨U.1,U.2,atLevel_work j f zeroTape _ (fun i=>(P i).2.2)⟩
theorem blockedHot_fee (get:X→X→Records X L E×ℕ) (xs:List X) (d:Fin (N+1)→E→X→X→Fraction×ℕ) (lam:Fraction×ℕ)
    (s k w c:ℕ) (G:Fits get s k) (x:X) (j:ℕ)
    (V:∀i e x y,(d i e x y).1.valid ∧ (d i e x y).1.width≤w ∧ (d i e x y).2≤c)
    (B:lam.1.width≤w) (C:lam.2≤c):
    (atLevel N j (fun i=>blockRead get xs (d i) lam x) false).2≤clippedBill N (blockBill xs.length s k w c) :=
  atLevel_work j _ false _ (fun i=>blockRead_fee get xs (d i) lam s k w c G x (V i) B C)
theorem terminalHot_fee (get:X→X→Records X L E×ℕ) (d:Option (Fin (N+1))→E→X→X→Fraction×ℕ)
    (b:Fraction×ℕ) (old:X→X→Fraction×ℕ) (s k key w c:ℕ) (G:Fits get s k) (x y:X)
    (V:∀i e x y,(d i e x y).1.valid ∧ (d i e x y).1.width≤w ∧ (d i e x y).2≤c)
    (B:b.1.width≤w) (C:b.2≤c) (O:(old x y).1.valid ∧ (old x y).1.width≤w ∧ (old x y).2≤c):
    let r:=terminalRead get N key d b old x y
    r.1.valid ∧ r.1.width≤boardWidth s w ∧ r.2≤emitDirectionFee N key+jointBill (N+2) s k w c+3 := by
  have Z:=jointRead_fee get (directions N key).1 d b old s k w c G x y V B C O
  have P:=Z.2.2;rw [(directions_spec N key).1] at P
  exact ⟨Z.1,Z.2.1,Nat.add_le_add_right (Nat.add_le_add (directions_spec N key).2 P) 3⟩
#print axioms profileHot_fee
#print axioms blockedHot_fee
#print axioms terminalHot_fee
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
