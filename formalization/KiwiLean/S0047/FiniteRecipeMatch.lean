import KiwiLean.S0047.FinitePieceTree

/-! Match a list of signed-square recipes against a fixed list of target column multisets. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape

def Recipe.columns (lib : List Tile) (u c : List ℕ) (p : Recipe) : Bool :=
  match p.eval lib with
  | none => false
  | some t => t.both && decide (t.src.Perm u ∧ t.cols.Perm c)

theorem Recipe.columns_sound {lib : List Tile} (good : ∀ t ∈ lib, t.Valid)
    {p : Recipe} {u c : List ℕ} (h : p.columns lib u c = true) :
    Both (rowsShape u) (columnShape c) := by
  unfold columns at h
  cases e : p.eval lib with
  | none => simp [e] at h
  | some t =>
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨eq,a,b⟩ := h
    have H := p.valid good e
    unfold Tile.Valid at H
    erw [ite_eq_left eq] at H
    unfold rowsShape at *
    rwa [Marked.perm_shape a,Marked.perm_shape b] at H

def matching (lib : List Tile) (u : List ℕ) : List (List ℕ) → List Recipe → Bool
  | [], [] => true
  | c::cs, p::ps => p.columns lib u c && matching lib u cs ps
  | _, _ => false

theorem matching_sound {lib : List Tile} (good : ∀ t ∈ lib, t.Valid)
    {u : List ℕ} {cs : List (List ℕ)} {ps : List Recipe} (ok : matching lib u cs ps = true) :
    ∀ c ∈ cs, Both (rowsShape u) (columnShape c) := by
  induction cs generalizing ps with
  | nil => simp
  | cons c cs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [matching,Bool.and_eq_true] at ok
      rw [List.forall_mem_cons]
      exact ⟨Recipe.columns_sound good ok.1, ih ok.2⟩

#print axioms matching_sound
end
end KiwiLean.S0047.FiniteCore.Pieces
