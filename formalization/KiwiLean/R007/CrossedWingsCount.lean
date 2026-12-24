import KiwiLean.R007.CrossedWings
import KiwiLean.R007.ConjugateCountStep
/-! Raw-cardinality comparison on genuine ordinary partitions. The
bin factors are literal finite fibers, and the normalization is an
ordinary Cauchy--Schwarz bound; it is not an asymptotic equivalent. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace KiwiLean.R007.Switch
open Finset YoungDiagram

abbrev GoodAt (n:ℕ):={x:atArea n // gapTests (fun _=>0) x.val}
def binKeyOf {n:ℕ} (x:atArea n):BinKey n :=
 let d:=x.val.d
 let v:=x.val.counts
 have area:d^2+arrayMass v.1+arrayMass v.2=n:=x.property
 (⟨d,Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega))⟩,
  ⟨arrayMass v.1,Nat.lt_succ_of_le (by omega)⟩)

def goodBins (n:ℕ):GoodAt n ≃ Σi:BinKey n,Bin n i where
  toFun x:= ⟨binKeyOf x.val,⟨⟨x.val.val.counts,x.val.property⟩,x.property,rfl⟩⟩
  invFun x:= ⟨⟨⟨x.1.1.val,x.2.val.val⟩,x.2.val.property⟩,x.2.property.1⟩
  left_inv x:=by rcases x with ⟨⟨⟨d,x⟩,a⟩,h⟩;rfl
  right_inv x:=by
    rcases x with ⟨⟨⟨d,hd⟩,⟨m,hm⟩⟩,⟨⟨v,hv⟩,h,ht⟩⟩
    change ArrayPair d at v
    change sizeOfArrays d v=n at hv
    change gapTests (fun _=>0) ⟨d,v⟩ at h
    change arrayMass v.1=m at ht
    subst m;rfl

abbrev OrderedParts (n:ℕ):={v:Nat.Partition n×Nat.Partition n //
    Dominates (ofPartition v.1) (ofPartition v.2)}
abbrev ConjParts (n:ℕ):={p:Nat.Partition n //
    Dominates (ofPartition p.conjugate) (ofPartition p)}

def liveDominates {n:ℕ} (p:Nat.Partition n×Nat.Partition n):Prop:=
  Dominates (ofPartition p.1) (ofPartition p.2)
def codeDominates {n:ℕ} (v:atArea n×atArea n):Prop:=Dominates v.1.val.shape v.2.val.shape

def codePair (n:ℕ):Nat.Partition n×Nat.Partition n ≃ atArea n × atArea n :=
  (codesAtSize n).prodCongr (codesAtSize n)
theorem live_code_dominates {n:ℕ} (p:Nat.Partition n×Nat.Partition n):
    liveDominates p ↔ codeDominates (codePair n p) := by
  have h₁:=encode_shape p.1
  have h₂:=encode_shape p.2
  change Dominates (ofPartition p.1) (ofPartition p.2) ↔
    Dominates (encodePart p.1).shape (encodePart p.2).shape
  rw [h₁,h₂]

def toOrdered (n:ℕ):OrderedParts n≃Ordered n:=
  (codePair n).subtypeEquiv (p:=liveDominates) (q:=codeDominates) live_code_dominates

def conjPartsGood (n:ℕ):ConjParts n≃GoodAt n:=conjugateEquiv n

theorem conjugate_square_le_comparison (n:ℕ):
    (Nat.card (ConjParts n))^2 ≤
      ((Nat.sqrt n+1)*(n+1))*Nat.card (OrderedParts n) := by
  classical
  letI : ∀i:BinKey n,Finite (Bin n i):=fun i=>Finite.of_injective (fun v:Bin n i=>v.val) Subtype.val_injective
  let c:BinKey n→ℕ:=fun i=>Nat.card (Bin n i)
  have f:(∑i:BinKey n,c i)^2 ≤ Fintype.card (BinKey n)*(∑i:BinKey n,(c i)^2) := by
    simpa only [Finset.card_univ,Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=c)
  have g : (∑i:BinKey n,c i^2) ≤ Nat.card (OrderedParts n):=
    (sum_squared_bins n).trans_eq (Nat.card_congr (toOrdered n)).symm
  have E:Nat.card (ConjParts n)=∑i:BinKey n,c i:=by
    rw [Nat.card_congr ((conjPartsGood n).trans (goodBins n)),Nat.card_sigma]
  rw [E]
  simpa only [BinKey,Fintype.card_prod,Fintype.card_fin] using f.trans (Nat.mul_le_mul_left _ g)

#print axioms conjugate_square_le_comparison
end KiwiLean.R007.Switch

