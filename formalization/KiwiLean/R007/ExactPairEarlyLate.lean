import KiwiLean.R007.FullPairedCharge
/-! An arbitrary strictly macroscopic split of both physical shapes.
Every early inequality sees the outside only by two count differences;
every later one sees each early oriented wing pair by its terminal
weighted gap. Holds even for unequal Durfee sides and empty packets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

def tailCap {w:ℕ}(L k:ℕ)(v:Fin w→ℕ):ℕ:=∑i,min k (L+i.val+1)*v i

theorem packed_cut {L w:ℕ}(k:ℕ)(v:Fin L→ℕ)(t:Fin w→ℕ):
    cappedMass k (Fin.append v t)=cappedMass k v+tailCap L k t:=by
  unfold cappedMass tailCap;rw[Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]

theorem packed_low {L w k:ℕ}(hk:k≤L)(v:Fin L→ℕ)(t:Fin w→ℕ):
    cappedMass k (Fin.append v t)=cappedMass k v+k*tailCount t:=by
  rw [packed_cut];congr 1
  unfold tailCap tailCount;rw[mul_sum]
  apply sum_congr rfl;intro i _
  rw[min_eq_left (show k≤L+i.val+1 by omega)]

theorem packed_high {L w k:ℕ}(hk:L≤k)(v:Fin L→ℕ)(t:Fin w→ℕ):
    cappedMass k (Fin.append v t)=arrayMass v+tailCap L k t:=by
  rw[packed_cut];congr 1
  unfold cappedMass arrayMass
  apply sum_congr rfl;intro i _
  rw[min_eq_right (by have p:=i.isLt;omega)]

def lowTest {L:ℕ} (a b:Fin L→ℕ)(t:ℤ):Prop:=
  ∀k≤L,0≤(cappedMass k a:ℤ)-cappedMass k b+(k:ℤ)*t

def lateTest {u v:ℕ} (L:ℕ)(a:Fin u→ℕ)(c:Fin v→ℕ)(z Δ:ℤ):Prop:=
  ∀k:ℕ,L<k→k≤min (L+u) (L+v)→ 0≤z+(tailCap L k a:ℤ)-tailCap L k c+(k:ℤ)*Δ

def earlyEnd {L:ℕ} (a b:Fin L→ℕ):ℤ:=(arrayMass a:ℤ)-arrayMass b
def shift {u v:ℕ} (a:Fin u→ℕ)(c:Fin v→ℕ)(Δ:ℤ):ℤ:=Δ+tailCount a-tailCount c

theorem oriented_split {L u v:ℕ}(a b:Fin L→ℕ)(A:Fin u→ℕ)(B:Fin v→ℕ)(Δ:ℤ):
    (∀k≤min (L+u) (L+v), 0≤(cappedMass k (Fin.append a A):ℤ)-cappedMass k (Fin.append b B)+(k:ℤ)*Δ) ↔
       lowTest a b (shift A B Δ) ∧ lateTest L A B (earlyEnd a b) Δ:=by
  have E(k:ℕ)(hk:k≤L):(cappedMass k (Fin.append a A):ℤ)-cappedMass k (Fin.append b B)+(k:ℤ)*Δ=
     (cappedMass k a:ℤ)-cappedMass k b+(k:ℤ)*shift A B Δ:=by
    rw [packed_low hk,packed_low hk];unfold shift;push_cast;ring
  have F(k:ℕ)(hk:L<k):(cappedMass k (Fin.append a A):ℤ)-cappedMass k (Fin.append b B)+(k:ℤ)*Δ=
     earlyEnd a b+(tailCap L k A:ℤ)-tailCap L k B+(k:ℤ)*Δ:=by
    rw [packed_high hk.le,packed_high hk.le];unfold earlyEnd;push_cast;ring
  constructor
  · intro H;constructor
    · intro k hk;rw[←E k hk];exact H k (by omega)
    · intro k hk h;rw[←F k hk];exact H k h
  · rintro ⟨hl,hh⟩ k h
    by_cases hk:k≤L
    · rw[E k hk];exact hl k hk
    · rw[F k (lt_of_not_ge hk)];exact hh k (lt_of_not_ge hk) h

def rawAccept {L u v:ℕ}(x y:ArrayPair L)(A:ArrayPair u)(B:ArrayPair v):Prop:=
  (lowTest x.1 y.1 (shift A.1 B.1 ((u:ℤ)-v)) ∧ lateTest L A.1 B.1 (earlyEnd x.1 y.1) ((u:ℤ)-v)) ∧
  (lowTest y.2 x.2 (shift B.2 A.2 ((v:ℤ)-u)) ∧ lateTest L B.2 A.2 (earlyEnd y.2 x.2) ((v:ℤ)-u))

theorem exact_paired_tests {L u v:ℕ}(x y:ArrayPair L)(A:ArrayPair u)(B:ArrayPair v)
    (same:sizeOfArrays (L+u) (extendPair x A)=sizeOfArrays (L+v) (extendPair y B)):
    Dominates (DurfeeCode.mk (L+u) (extendPair x A)).shape (DurfeeCode.mk (L+v) (extendPair y B)).shape
       ↔ rawAccept x y A B:=by
  rw [pair_common_capped _ _ same]
  unfold rawAccept
  rw [←oriented_split,←oriented_split]
  dsimp only [extendPair]
  have Z (k a b:ℕ)(i j:ℕ): k*(L+j)+b≤k*(L+i)+a ↔ 0≤(a:ℤ)-b+(k:ℤ)*((i:ℤ)-j):=by
    zify
    constructor <;> intro H <;> linarith only[H]
  simp only[Z,min_comm (L+v) (L+u)]

#print axioms exact_paired_tests
end KiwiLean.R007.BlockFourier.MacroBridge
