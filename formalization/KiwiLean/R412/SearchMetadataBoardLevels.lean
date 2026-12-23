import KiwiLean.R412.SearchMetadataBoardFee
import KiwiLean.R412.SearchStaticNatural
import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.RationalTerminal
/-! Bind the metered route folds to literal Tables.profile/blocked/terminal.
Out-of-range clock queries inspect at most N+1 counter cells; the final
vector includes the radial coordinate none and all selected clock levels. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork Bump.Exact StaticMeter ForestMeter Adaptive
variable {A X I L E:Type} {N m M:ℕ} {n:E→ℕ}
def atLevel (N j:ℕ) (f:Fin (N+1)→A×ℕ) (fallback:A) : A×ℕ :=
  let v:=unaryLE (N+1) j
  if e:v.1=true then (fallback,v.2+3)
  else
    let u:Fin(N+1):=⟨j,by
      have q:¬N+1≤j:=fun hj=>e ((unaryLE_val (N+1) j).1.trans (decide_eq_true hj))
      omega⟩
    let a:=f u;(a.1,v.2+a.2+4)
theorem atLevel_val (j:ℕ) (f:Fin(N+1)→A×ℕ) (fallback:A) :
    (atLevel N j f fallback).1=if h:j≤N then (f ⟨j,Nat.lt_succ_of_le h⟩).1 else fallback := by
  by_cases h:j≤N
  · have t:¬N+1≤j:=by omega
    simp only [atLevel,(unaryLE_val ..).1,decide_eq_true_iff,t,dif_neg,not_false_eq_true,
      dif_pos h]
  · have t:N+1≤j:=by omega
    simp only [atLevel,(unaryLE_val ..).1,decide_eq_true_iff,t,dif_pos,dif_neg h]
theorem atLevel_work (j:ℕ) (f:Fin(N+1)→A×ℕ) (fallback:A) (c:ℕ) (H:∀u,(f u).2≤c) :
    (atLevel N j f fallback).2≤(2*(N+1)+1)+c+4 := by
  have B:=(unaryLE_val (N+1) j).2
  unfold atLevel;dsimp only;split
  next _=>omega
  next h=>
    have s:j<N+1:=by
      by_contra ht;exact h ((unaryLE_val (N+1) j).1.trans (decide_eq_true (le_of_not_gt ht)))
    have V:=H ⟨j,s⟩;omega
def directions (N k:ℕ) :=
  let l:=physicalRange (N+1);let t:=mapRecords (@some (Fin (N+1))) l.1
  (none::t.1,l.2*(k+1)+t.2*(k+1)+4)
theorem directions_cover (N k:ℕ) (i:Option (Fin (N+1))) : i∈(directions N k).1 := by
  cases i <;>simp [directions,physicalRange_val,mapRecords_val]
theorem directions_spec (N k:ℕ) :
    (directions N k).1.length=N+2 ∧ (directions N k).2≤8*(N+2)^2*(k+1)+(4*(N+1)+1)*(k+1)+4 := by
  simp only [directions,List.length_cons,physicalRange_val,mapRecords_val,List.length_map,List.length_finRange,mapRecords_cost]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (physicalRange_cost (N+1))) _) _⟩
variable [DecidableEq X] (T:Tables X I L E N m n) (get:X→X→Records X L E×ℕ)
theorem tableProfile_spec (G:Models T.board get) (y:Point m) (b:Fraction×ℕ) (B:b.1.read=T.b)
    (d:Fin(N+1)→E→X→X→Fraction×ℕ) (D:∀i e x z,(d i e x z).1.read=T.normalized M y i e x z)
    (w c:ℕ) (V:∀i e a z,(d i e a z).1.valid ∧ (d i e a z).1.width≤w ∧ (d i e a z).2≤c)
    (W:b.1.width≤w) (C:b.2≤c) (j:ℕ) (x z:X):
    (atLevel N j (fun i=>profileRead get (d i) b x z) zeroTape).1.read=T.profile M y j x z := by
  rw [atLevel_val];unfold Tables.profile
  by_cases h:j≤N
  · rw [dif_pos h,dif_pos h,profileRead_spec _ _ G _ _ _ _ w c (V _) W C,B]
    simp only [D]
  · rw [dif_neg h,dif_neg h];exact zeroTape_ok.1
theorem tableBlocked_spec [Fintype X] (G:Models T.board get) (xs:List X) (all:∀u,u∈xs) (y:Point m)
    (lam:Fraction×ℕ) (L0:lam.1.valid) (L1:lam.1.read=T.lambda M)
    (d:Fin (N+1)→E→X→X→Fraction×ℕ) (D:∀i e x z,(d i e x z).1.read=(T.strip y i e).d x z)
    (w c:ℕ) (V:∀i e a z,(d i e a z).1.valid ∧ (d i e a z).1.width≤w ∧ (d i e a z).2≤c)
    (j:ℕ) (x:X):
    (atLevel N j (fun i=>blockRead get xs (d i) lam x) false).1=true ↔ x∈T.blocked M y j := by
  rw [atLevel_val];unfold Tables.blocked;by_cases h:j≤N
  · rw [dif_pos h,dif_pos h,blockRead_spec _ _ G xs all _ lam L0 w c (V _),L1];simp only [D]
  · simp only [dif_neg h,Bool.false_eq_true,Finset.notMem_empty]
theorem tableTerminal_spec (G:Models T.board get) (xs:∀u,u∈T.vertices) (y:Point m)
    (S:Stage X M) (raw:E→X→ℚ) (delta:ℚ) (b:Fraction×ℕ) (B:b.1.read=T.b)
    (d:Option (Fin(N+1))→E→X→X→Fraction×ℕ)
    (D:∀i e x z,(d i e x z).1.read=T.vector M delta raw y i e x z)
    (old:X→X→Fraction×ℕ) (O:∀x z,(old x z).1.valid ∧ (old x z).1.read=S.previous x z)
    (w c k:ℕ) (V:∀i e a z,(d i e a z).1.valid ∧ (d i e a z).1.width≤w ∧ (d i e a z).2≤c)
    (W:b.1.width≤w) (C:b.2≤c) (x z:X):
    (jointRead get (directions N k).1 d b old x z).1.read=T.terminal delta raw y S x z := by
  rw [jointRead_spec _ _ G _ (directions_cover N k) _ _ _ _ _ w c V W C (O x z).1,
    Tables.terminal,square_eq xs,B]
  simp only [D,fun x z=>(O x z).2]
#print axioms tableProfile_spec
#print axioms tableBlocked_spec
#print axioms tableTerminal_spec
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
