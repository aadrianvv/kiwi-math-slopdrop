import KiwiLean.ClumsyPacking.AuditA4Lattice
import KiwiLean.ClumsyPacking.AuditA4ForestFormula
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace KiwiLean.AuditA4
open SimpleGraph

theorem unitStep_neg {u : Point} (h : unitStep u) : unitStep (-u) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [unitStep]

def cellGraph (s : Finset Point) : SimpleGraph ↥s where
  Adj a b := unitStep (b.val-a.val)
  symm := ⟨by
    intro a b hab
    have H := unitStep_neg hab
    simpa [neg_sub] using H⟩
  loopless := ⟨by
    intro a h
    have H := unitStep_height_ne_zero h
    change height (a.val-a.val)≠0 at H
    simp at H⟩

theorem walk_displacement_box {s : Finset Point} {a b : ↥s}
    (p : (cellGraph s).Walk a b) : InBox (p.length : ℤ) (b.val-a.val) := by
  induction p with
  | nil => simp [InBox]
  | @cons a u b h p ih =>
    have H := unitStep_inBox h
    have HA : |b.val.1-a.val.1|≤|b.val.1-u.val.1|+|u.val.1-a.val.1| := abs_sub_le _ _ _
    have HB : |b.val.2-a.val.2|≤|b.val.2-u.val.2|+|u.val.2-a.val.2| := abs_sub_le _ _ _
    change |u.val.1-a.val.1|≤1 ∧ |u.val.2-a.val.2|≤1 at H
    change |b.val.1-u.val.1|≤(p.length:ℤ) ∧ |b.val.2-u.val.2|≤(p.length:ℤ) at ih
    change |b.val.1-a.val.1|≤((p.length:ℕ)+1:ℤ) ∧ |b.val.2-a.val.2|≤((p.length:ℕ)+1:ℤ)
    exact ⟨by linarith [H.1,ih.1],by linarith [H.2,ih.2]⟩

theorem connected_displacement_box {s : Finset Point} (h : (cellGraph s).Connected)
    (a b : ↥s) : InBox ((s.card:ℤ)-1) (b.val-a.val) := by
  classical
  obtain ⟨w⟩ := h a b
  let p := w.bypass
  have H := walk_displacement_box p
  have HL := w.bypass_isPath.support_nodup.length_le_card
  rw [Walk.length_support,Fintype.card_coe] at HL
  have HQ : (p.length:ℤ)≤(s.card:ℤ)-1 := by
    change p.length+1≤s.card at HL
    omega
  exact ⟨H.1.trans HQ,H.2.trans HQ⟩

structure Shape (k : ℕ) where
  cells : Finset Point
  has_origin : (0 : Point) ∈ cells
  card_le : cells.card≤k
  connected : (cellGraph cells).Connected

theorem shape_inBox {k : ℕ} (C : Shape k) (v : ↥C.cells) :
    InBox ((k:ℤ)-1) v.val := by
  have H := connected_displacement_box C.connected ⟨0,C.has_origin⟩ v
  have hk : (C.cells.card:ℤ)≤k := by exact_mod_cast C.card_le
  simp only [sub_zero] at H
  exact ⟨H.1.trans (by linarith),H.2.trans (by linarith)⟩

noncomputable def shapeTree {k : ℕ} (C : Shape k) : SimpleGraph ↥C.cells :=
  C.connected.exists_isTree_le.choose

theorem shapeTree_le {k : ℕ} (C : Shape k) : shapeTree C≤cellGraph C.cells :=
  C.connected.exists_isTree_le.choose_spec.1

theorem shapeTree_isTree {k : ℕ} (C : Shape k) : (shapeTree C).IsTree :=
  C.connected.exists_isTree_le.choose_spec.2

#print axioms shape_inBox
end KiwiLean.AuditA4
