import KiwiLean.S0047.NarrowBottomHook
import KiwiLean.S0047.NarrowLeadingCapacity
import KiwiLean.S0047.NarrowColumnSlots
import Mathlib.Data.Finset.Sum
/-! Place the physical bottom codes of the staircase tabloid into the actual
hook; merge the remaining fixed colors with them in increasing order. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open Slonim
open scoped BigOperators Classical

def hookColors {j H:ℕ} (h:j.choose 2<H) (c:Fin H):Finset (Fin j):=
  univ.filter (fun a=>c∈bottomSlots h a)

theorem hookColors_card {j:ℕ} (μ:YoungDiagram) (h:j.choose 2<μ.colLen 0) (c:Fin (μ.colLen 0)):
    (hookColors h c).card=hookRemoved μ j c:=by
  by_cases a:c.val=0
  · have eq:hookColors h c=univ:=by ext i;simp [hookColors,bottomSlots_mem,a]
    simp [eq,hookRemoved,a]
  · have cap:(hookColors h c).card≤1:=by
      apply card_le_one.mpr;intro b hb d hd
      exact bottomSlots_unique h a (mem_filter.mp hb).2 (mem_filter.mp hd).2
    have occ:0<(hookColors h c).card ↔ c.val≤j.choose 2:=by
      rw [card_pos];simpa [Finset.Nonempty,hookColors] using bottomSlots_occupied h (k:=c) (by omega)
    simp only [hookRemoved,a,ite_false]
    split <;> omega

theorem hookColors_margin {j H:ℕ} (h:j.choose 2<H) (i:Fin j):
    (univ.filter (fun c=>i∈hookColors h c)).card=i.val+1:=by
  have E:univ.filter (fun c=>i∈hookColors h c)=bottomSlots h i:=by ext c;simp [hookColors]
  rw [E,bottomSlots_card]

def fixedColors {j k H:ℕ} (h:j.choose 2<H) (Q:Fin H→Finset (Fin k)) (c:Fin H):Finset (Fin (j+k)):=
  (((hookColors h c).disjSum (Q c)).map finSumFinEquiv.toEmbedding)

theorem fixed_card {j k H:ℕ} (h:j.choose 2<H) (Q:Fin H→Finset (Fin k)) (c:Fin H):
    (fixedColors h Q c).card=(hookColors h c).card+(Q c).card:=by
  simp [fixedColors]

theorem fixed_left {j k H:ℕ} (h:j.choose 2<H) (Q:Fin H→Finset (Fin k)) (c:Fin H) (i:Fin j):
    Fin.castAdd k i∈fixedColors h Q c ↔ i∈hookColors h c:=by
  change finSumFinEquiv (Sum.inl i)∈_ ↔ _
  simp [fixedColors]

theorem fixed_right {j k H:ℕ} (h:j.choose 2<H) (Q:Fin H→Finset (Fin k)) (c:Fin H) (i:Fin k):
    Fin.natAdd j i∈fixedColors h Q c ↔ i∈Q c:=by
  change finSumFinEquiv (Sum.inr i)∈_ ↔ _
  simp [fixedColors]

theorem physical_column_length {j k:ℕ} (μ:YoungDiagram) (width:j≤μ.rowLen 0)
    (h:j.choose 2<μ.colLen 0) (P:Fin (μ.colLen 0)→Finset (Fin j)) (Q:Fin (μ.colLen 0)→Finset (Fin k))
    (size:∀c,(P c).card+(Q c).card=residualHeight μ j c) (c):
    (fixedColors h Q c).card+(P c).card=μ.rowLen c:=by
  rw [fixed_card,hookColors_card]
  have dom:hookRemoved μ j c≤μ.rowLen c:=by
    by_cases zero:c.val=0
    · simpa only [hookRemoved,zero,ite_true] using width
    · have pos:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr c.isLt)
      simp only [hookRemoved,zero,ite_false];split <;> omega
  have H:=size c
  unfold residualHeight at H
  omega

#print axioms physical_column_length
#print axioms hookColors_margin
end
end KiwiLean.S0047.NarrowGate
