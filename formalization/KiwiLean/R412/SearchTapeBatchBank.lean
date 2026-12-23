import KiwiLean.R412.SearchTapeCoinBank
import KiwiLean.R412.SearchFairSupply
import KiwiLean.R412.SearchTapeAddress

/-! Address a batch by its true trial ordinal, centre number and printed
source name. The finite semantic tensor is serialized in precisely this
order; fetches only inspect the parsed Boolean list, not the tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
namespace KiwiLean.R412.BitWork
variable {X:Type} {M t:ℕ}
abbrev CoinAddr (X:Type) (M t:ℕ):=Fin t×Fin M×X
def batchKeys (xs:List X) (M t:ℕ):=List.finRange t ×ˢ (List.finRange M ×ˢ xs)
def batchKeyEq (eq:X→X→Bool×ℕ) : CoinAddr X M t→CoinAddr X M t→Bool×ℕ :=
  bothKeys (fun a b=>eqAddr a.val b.val) (bothKeys (fun a b=>eqAddr a.val b.val) eq)
def batchLeaves (u:RawBatchTape X M t) (p:CoinAddr X M t):=u p.1 p.2.1 p.2.2
def batchCells (xs:List X) (M t:ℕ) (bits:Word) := parseFields (M+5) (batchKeys xs M t) bits
def savedCoins (eq:X→X→Bool×ℕ) (rows:List (CoinAddr X M t×Word)) (j:Fin t) (i:Fin M) (x:X) :=
  fetchField (batchKeyEq eq) (M+5) rows (j,i,x)

theorem batchKeyEq_ok (eq:X→X→Bool×ℕ) (e:∀x y,(eq x y).1=true ↔ x=y) (a b:CoinAddr X M t) :
    (batchKeyEq eq a b).1=true ↔ a=b := by
   have natFin {r} (i k:Fin r) : (eqAddr i.val k.val).1=true ↔ i=k := (eqAddr_read ..).1.trans Fin.ext_iff.symm
   exact bothKeys_eq _ _ natFin (bothKeys_eq _ _ natFin e) a b

theorem batchKeyEq_fee (eq:X→X→Bool×ℕ) (k:ℕ) (e:∀x y,(eq x y).2≤k) (a b:CoinAddr X M t) :
    (batchKeyEq eq a b).2≤2*t+2*M+k+10 := by
  have P:=(eqAddr_read a.1.val b.1.val).2;have Q:=(eqAddr_read a.2.1.val b.2.1.val).2
  have A:=b.1.isLt;have B:=b.2.1.isLt;have Z:=e a.2.2 b.2.2
  change (eqAddr _ _).2+((eqAddr _ _).2+(eq _ _).2+3)+3≤_;omega

theorem savedCoins_read (eq:X→X→Bool×ℕ) (e:∀x y,(eq x y).1=true ↔ x=y) (xs:List X) (h:∀x,x∈xs)
    (u:RawBatchTape X M t) (tail:Word) (j:Fin t) (i:Fin M) (x:X) :
    let a:=(batchCells xs M t (rawSequence (batchLeaves u) (batchKeys xs M t)++tail)).1.1
    value (savedCoins eq a j i x).1=((batchEquiv X M t u) j i x).val ∧
      (savedCoins eq a j i x).1.length=M+5 := by
  intro a
  have K:(j,i,x)∈batchKeys xs M t := List.mem_product.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨List.mem_finRange _,h _⟩⟩
  have Q:(savedCoins eq a j i x).1=List.ofFn (u j i x):=
    fetchField_read (batchKeyEq eq) (batchKeyEq_ok eq e) (batchLeaves u) (batchKeys xs M t) tail _ K
  rw [Q];exact ⟨rfl,List.length_ofFn⟩

theorem savedCoins_fee (eq:X→X→Bool×ℕ) (k:ℕ) (E:∀x y,(eq x y).2≤k)
    (rows:List (CoinAddr X M t×Word)) (j:Fin t) (i:Fin M) (x:X) :
    (savedCoins eq rows j i x).2≤(1+rows.length*((2*t+2*M+k+10)+3))+(2+3*(M+5))+3 :=
  fetchField_work (batchKeyEq eq) _ _ (batchKeyEq_fee eq k E) _ _

theorem batchCells_fee (xs:List X) (M t:ℕ) (bits:Word) :
    (batchCells xs M t bits).2≤2+(t*(M*xs.length))*(5+3*(M+5)) := by
  simpa only [batchCells,batchKeys,List.length_product,List.length_finRange] using parseFields_work (M+5) (batchKeys xs M t) bits

#print axioms savedCoins_read
#print axioms savedCoins_fee
#print axioms batchCells_fee
end KiwiLean.R412.BitWork
