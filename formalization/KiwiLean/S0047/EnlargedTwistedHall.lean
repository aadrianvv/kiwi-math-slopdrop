import KiwiLean.S0047.EnlargedHallPhysicalColumns
import KiwiLean.S0047.EnlargedLowPalette
/-! Read both Hall colour tables on the very same optional physical slot. In
particular, regular colours (unlike marked colours) need not vanish there. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

def optionBits {w d:ℕ} (H:Option (Fin w)→Finset (Fin d)) (c:ℕ) (j:Fin (w+1)):ℕ:=
  if h:c<d then if (⟨c,h⟩:Fin d)∈H (finSuccEquiv w j) then 1 else 0 else 0

lemma option_bits_bound {w d:ℕ} (H:Option (Fin w)→Finset (Fin d)) (c j):
    optionBits H c j≤1:=by unfold optionBits;split_ifs <;>omega

lemma option_bits_mass {w d:ℕ} (H:Option (Fin w)→Finset (Fin d)) (c:Fin d):
    (∑j,optionBits H c j)=(univ.filter (fun j=>c∈H j)).card:=by
  simp only [optionBits,dite_eq_left c.isLt,Fin.eta,Finset.card_filter]
  exact (finSuccEquiv w).sum_comp (fun j=>if c∈H j then 1 else 0)

lemma option_bits_total {w d:ℕ} (H:Option (Fin w)→Finset (Fin d)) (j:Fin (w+1)):
    blockLoad (optionBits H) 0 d j=(H (finSuccEquiv w j)).card:=by
  simp only [blockLoad,Nat.zero_add,←Fin.sum_univ_eq_sum_range,optionBits,dite_eq_left (Fin.isLt _),Fin.eta]
  rw [←Finset.card_filter];simp

lemma option_bits_empty {w d:ℕ} (H:Option (Fin w)→Finset (Fin d)) (he:H none=∅) (c:ℕ):
    optionBits H c 0=0:=by simp [optionBits,he]

#print axioms option_bits_total
#print axioms option_bits_mass
end
end KiwiLean.S0047.ColumnLR
