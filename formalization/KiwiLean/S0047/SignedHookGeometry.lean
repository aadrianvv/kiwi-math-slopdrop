import KiwiLean.S0047.SignedWideReserve
import Mathlib.Order.Interval.Finset.Nat
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl Finset
open scoped Classical

/-- Arms after the corner: width w+1 and height h+1. -/
def hookArms (w h:ℕ):YoungDiagram where
  cells:=(range (h+1) ×ˢ {0}) ∪ ({0} ×ˢ Icc 1 w)
  isLowerSet:=by
    rintro ⟨i,l⟩ ⟨a,b⟩ H hi
    have I:a ≤ i:=H.1;have L:b≤l:=H.2
    change (i,l)∈(range (h+1) ×ˢ ({0}:Finset ℕ)) ∪ (({0}:Finset ℕ) ×ˢ Icc 1 w) at hi
    change (a,b)∈(range (h+1) ×ˢ ({0}:Finset ℕ)) ∪ (({0}:Finset ℕ) ×ˢ Icc 1 w)
    simp only [mem_union,mem_product,mem_range,mem_singleton,mem_Icc] at hi ⊢
    rcases hi with ⟨s,rfl⟩|⟨rfl,s,t⟩
    · exact Or.inl ⟨by omega,by omega⟩
    · by_cases z:b=0
      · exact Or.inl ⟨by omega,z⟩
      · exact Or.inr ⟨by omega,by omega,by omega⟩

theorem mem_hookArms {w h a b:ℕ}:(a,b)∈hookArms w h ↔ (a≤h ∧ b=0) ∨ (a=0 ∧ 0<b ∧ b≤w):=by
  change (a,b)∈(range (h+1) ×ˢ ({0}:Finset ℕ)) ∪ (({0}:Finset ℕ) ×ˢ Icc 1 w) ↔ _
  simp only [mem_union,mem_product,mem_range,mem_singleton,mem_Icc];omega

theorem hookArms_width (w h:ℕ):(hookArms w h).rowLen 0=w+1:=by
  have E(b:ℕ):b<(hookArms w h).rowLen 0 ↔ b≤w:=by
    rw [←YoungDiagram.mem_iff_lt_rowLen,mem_hookArms];omega
  have :=E w;have :=E (w+1);omega

theorem hookArms_height (w h:ℕ):(hookArms w h).colLen 0=h+1:=by
  have E(a:ℕ):a<(hookArms w h).colLen 0 ↔ a≤h:=by
    rw [←YoungDiagram.mem_iff_lt_colLen,mem_hookArms];omega
  have :=E h;have :=E (h+1);omega

theorem hookArms_card (w h:ℕ):(hookArms w h).card=w+h+1:=by
  have sep:Disjoint (range (h+1) ×ˢ ({0}:Finset ℕ)) (({0}:Finset ℕ) ×ˢ Icc 1 w):=by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    have z:j=0:=mem_singleton.mp (mem_product.mp hi).2
    have G:=mem_Icc.mp (mem_product.mp hj).2
    omega
  change ((range (h+1) ×ˢ ({0}:Finset ℕ)) ∪ (({0}:Finset ℕ) ×ˢ Icc 1 w)).card=_
  rw [card_union_of_disjoint sep,card_product,card_product];simp;omega

theorem hookArms_le {w h u v:ℕ} (a:w≤u) (b:h≤v):hookArms w h≤hookArms u v:=by
  rintro ⟨i,c⟩ hi;rw [mem_hookArms] at hi ⊢;omega

theorem eq_hookArms {μ:YoungDiagram} {w h:ℕ} (W:μ.rowLen 0=w+1) (H:μ.colLen 0=h+1)
    (no:(1,1)∉μ):μ=hookArms w h:=by
  apply SetLike.ext;rintro ⟨i,c⟩
  rw [mem_hookArms]
  constructor
  · intro hit
    by_cases zero:c=0
    · subst c;have A:=YoungDiagram.mem_iff_lt_colLen.mp hit;exact Or.inl ⟨by omega,rfl⟩
    · have eq:i=0:=by
        by_contra q;exact no (μ.up_left_mem (by omega) (by omega) hit)
      subst i;have X:=YoungDiagram.mem_iff_lt_rowLen.mp hit;exact Or.inr ⟨rfl,by omega,by omega⟩
  · rintro (⟨a,rfl⟩|⟨rfl,b,c⟩)
    · apply YoungDiagram.mem_iff_lt_colLen.mpr;omega
    · apply YoungDiagram.mem_iff_lt_rowLen.mpr;omega

theorem hook_shave_fits {w h r q:ℕ} (bound:h≤q+1):shaveRows (hookArms w h) 1≤hookArms r q:=by
  rintro ⟨a,b⟩ h
  have F:=mem_hookArms.mp (shave_mem.mp h)
  apply mem_hookArms.mpr;omega

#print axioms eq_hookArms
#print axioms hook_shave_fits
end
end KiwiLean.S0047.Cut
