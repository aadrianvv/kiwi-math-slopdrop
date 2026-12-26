import KiwiLean.S0047.FiniteSevenPeak
import KiwiLean.S0047.FiniteDirectPieces

/-! Binary composition of small signed squares. Each branch carries
a choice of source orientation, and the left child carries the sign
guarantee. Every height is checked against the actual source rows. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Seven
set_option maxHeartbeats 1500000

structure Tile where
  src : List ℕ
  cols : List ℕ
  both : Bool

def Tile.Valid (x : Tile) : Prop :=
  if x.both then Both (rowsShape x.src) (columnShape x.cols)
  else SomeSign (rowsShape x.src) (columnShape x.cols)

lemma Tile.Valid.any {x : Tile} (h : x.Valid) :
    SomeSign (rowsShape x.src) (columnShape x.cols) := by
  unfold Valid at h
  split at h
  · exact ⟨true,h true⟩
  exact h

def Tile.join (x y : Tile) : Tile := ⟨x.src++y.src,x.cols++y.cols,x.both⟩

lemma Tile.Valid.join {x y : Tile} (hx : x.Valid) (hy : y.Valid) :
    (x.join y).Valid := by
  simp only [Valid,Tile.join] at hx ⊢
  split at hx <;> rename_i h
  · erw [ite_eq_left h]
    exact pair hx hy.any (Or.inl (List.Perm.refl _)) (List.Perm.refl _)
  erw [ite_eq_right h]
  exact single hx hy.any (Or.inl (List.Perm.refl _)) (List.Perm.refl _)

def Tile.turn (x : Tile) (h : ℕ) : Option Tile :=
  if h=0 then some x else
    if Peak x.src h then some ⟨profile x.src h,x.cols,x.both⟩ else none

lemma Tile.Valid.turn {x y : Tile} (hx : x.Valid) (h : ℕ) (e : x.turn h = some y) :
    y.Valid := by
  unfold Tile.turn at e
  split at e
  · cases e
    exact hx
  split at e
  · rename_i peak
    cases e
    unfold Valid at hx
    simp only [Valid,←profile_eq peak,rowsShape_rowLens]
    have H : columnShape x.src = (rowsShape x.src).transpose := by
      simp only [rowsShape,transpose_transpose]
    rw [H]
    split at hx <;> rename_i q
    · rw [ite_eq_left q]
      exact fun p => (hx p).source_transpose
    rw [ite_eq_right q]
    obtain ⟨p,hp⟩ := hx
    exact ⟨p,hp.source_transpose⟩
  contradiction

inductive Recipe where
  | leaf (i : ℕ)
  | link (height : ℕ) (left right : Recipe)

def Recipe.eval (lib : List Tile) : Recipe → Option Tile
  | .leaf i => lib[i]?
  | .link h l r => do
    let x ← eval lib l
    let y ← eval lib r
    (x.join y).turn h

theorem Recipe.valid {lib : List Tile} (good : ∀ a ∈ lib, Tile.Valid a)
    (p : Recipe) {a : Tile} (eq : p.eval lib = some a) : a.Valid := by
  induction p generalizing a with
  | leaf i => exact good a (List.mem_of_getElem? eq)
  | link h l r il ir =>
    rw [Recipe.eval] at eq
    cases e : l.eval lib with
    | none => simp [e] at eq
    | some x =>
      cases f : r.eval lib with
      | none => simp [e,f] at eq
      | some y =>
        rw [e,f] at eq
        exact ((il e).join (ir f)).turn h eq

def Recipe.verify (lib : List Tile) (u v : List ℕ) (p : Recipe) : Bool :=
  match p.eval lib with
  | none => false
  | some a => a.both && decide (a.src.Perm u ∧ Peak a.cols v.length ∧ profile a.cols v.length = v)

theorem Recipe.sound {lib : List Tile} (good : ∀ a ∈ lib, Tile.Valid a)
    {p : Recipe} {u : List ℕ} {μ : YoungDiagram}
    (pass : p.verify lib u μ.rowLens = true) :
    Both (rowsShape u) μ := by
  unfold Recipe.verify at pass
  cases e : p.eval lib with
  | none => simp [e] at pass
  | some a =>
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨both,perm,peak,rows⟩ := pass
    have H := p.valid good e
    have E : columnShape a.cols = μ := by
      apply YoungDiagram.equivListRowLens.injective
      apply Subtype.ext
      exact (profile_eq peak).trans rows
    rwa [Tile.Valid,ite_eq_left both,rowsShape_perm perm,E] at H

#print axioms Recipe.sound
end
end KiwiLean.S0047.FiniteCore.Pieces
