import KiwiLean.R412.SearchTapeTower
import KiwiLean.R412.SearchTapePackBound
import KiwiLean.R412.SearchTapeGuardedPrefix
import KiwiLean.R412.SearchLPTapeDot

/-! The retained state contains a physical old-distance array, not a
callback to the preceding nonlinear clock. Normalize each freshly
calculated distance once, before retaining it. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact Adaptive
variable {X:Type} {M:ℕ}

structure TapeStage (X:Type) (M:ℕ) where
  tree:TapeTower X M
  costs:List ((X×X)×Fraction)

def packMetric (f:X→X→Fraction×ℕ) (p:X×X) :=
  let v:=f p.1 p.2;let z:=pack v.1;(z.1,v.2+z.2+3)

def metricPage (xs:List X) (f:X→X→Fraction×ℕ) :=
  let r:=tabKeys (packMetric f) (xs ×ˢ xs)
  (r.1,r.2+3*(xs.length+1)^2+3)

def pageRead (eq:X→X→Bool×ℕ) (row:List ((X×X)×Fraction)) (u v:X) :=
  firstCell (bothKeys eq eq) zeroTape (u,v) row

theorem metricPage_lookup (xs:List X) (cover:∀x,x∈xs) (eq:X→X→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (f:X→X→Fraction×ℕ) (u v:X) :
    (pageRead eq (metricPage xs f).1 u v).1=(pack (f u v).1).1 :=
  firstCell_printed (bothKeys eq eq) (bothKeys_eq eq eq E E) zeroTape (packMetric f) _ _
    (List.mem_product.mpr ⟨cover u,cover v⟩)

theorem readPage_bits (xs:List X) (cover:∀x,x∈xs) (eq:X→X→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (f:X→X→Fraction×ℕ) (d:X→X→ℚ)
    (D:∀u v,(f u v).1.read=d u v) (w:ℕ) (W:∀u v,Short w (d u v)) (u v:X) :
    (pageRead eq (metricPage xs f).1 u v).1.valid ∧
    (pageRead eq (metricPage xs f).1 u v).1.width≤w+1 ∧
    (pageRead eq (metricPage xs f).1 u v).1.read=d u v := by
  rw [metricPage_lookup xs cover eq E f]
  have C:=certified_pack (f u v).1
  have P:=(pack_read (f u v).1).trans (D u v)
  exact ⟨C.1,C.2 _ (P.symm ▸ (W u v).within),P⟩

theorem pageRead_cost (eq:X→X→Bool×ℕ) (k:ℕ) (H:∀u v,(eq u v).2≤k)
    (s:List ((X×X)×Fraction)) (u v:X) :
    (pageRead eq s u v).2≤1+s.length*(2*k+6) := by
  have E (a b:X×X) : (bothKeys eq eq a b).2≤2*k+3 := by
    change (eq a.1 b.1).2+(eq a.2 b.2).2+3≤_
    have A:=H a.1 b.1;have B:=H a.2 b.2;omega
  exact firstCell_cost (bothKeys eq eq) _ E _ _ _

theorem metricPage_fee (xs:List X) (f:X→X→Fraction×ℕ) (w k:ℕ)
    (F:∀x y,(f x y).1.width≤w ∧ (f x y).2≤k) :
    (metricPage xs f).2≤(1+xs.length^2*(k+invBill w+8))+3*(xs.length+1)^2+3 := by
  have A (p:X×X) : (packMetric f p).2≤k+invBill w+3 :=
    Nat.add_le_add_right (Nat.add_le_add (F ..).2 (pack_charge _ _ (F ..).1)) 3
  have H:=tabKeys_cost (packMetric f) (xs ×ˢ xs) _ (fun j _=>A j)
  rw [List.length_product,←pow_two] at H
  exact Nat.add_le_add_right (Nat.add_le_add_right H _) _

def TapeStage.mean (s:TapeStage X M) (hm:0<M) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ) :
    Stage X M := ⟨s.tree.mean hm eq tag,fun u v=>(pageRead eq s.costs u v).1.read⟩

def TapeStage.init (x:X) : TapeStage X M:=⟨⟨x,[]⟩,[]⟩

theorem TapeStage.init_decode (x:X) (hm:0<M) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ) :
    (TapeStage.init x).mean hm eq tag=Stage.start x hm := by
  unfold TapeStage.mean Stage.start
  congr 1;funext _ _;exact zeroTape_ok.1

def TapeStage.put (s:TapeStage X M) (xs:List X) (h:ℕ) (split:SplitRows X M) (f:X→X→Fraction×ℕ) :=
  let p:=metricPage xs f;((⟨s.tree.push h split,p.1⟩:TapeStage X M),p.2+4)

theorem TapeStage.put_decode [DecidableEq X] (s:TapeStage X M) (hm:0<M)
    (eq:X→X→Bool×ℕ) (E:∀x y,(eq x y).1=true ↔ x=y) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (xs:List X) (cover:∀x,x∈xs) (h:ℕ) (z:SplitRows X M) (f:X→X→Fraction×ℕ) :
    ((s.put xs h z f).1).mean hm eq tag=(s.mean hm eq tag).save xs h (z.decode s.tree.root hm eq tag)
      (fun x y=>(f x y).1.read) := by
  rw [Stage.save_eq _ cover]
  have T:=s.tree.push_mean hm eq tag h z (fun x y=>(f x y).1.read)
  have V (u v:X) : (pageRead eq (metricPage xs f).1 u v).1.read=(f u v).1.read :=
    (congrArg Fraction.read (metricPage_lookup xs cover eq E f u v)).trans (pack_read _)
  exact congrArg₂ Stage.mk T (funext fun u=>funext (V u))

#print axioms readPage_bits
#print axioms metricPage_fee
#print axioms TapeStage.put_decode
end KiwiLean.R412.BitWork
