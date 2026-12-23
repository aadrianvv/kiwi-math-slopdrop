module

public import KiwiLean.S0696.BLinks
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D M : ℕ}

abbrev coordWithSum (D M : ℕ) (s : ZMod M) :=
  {x : Fin D → ZMod M // coordSum x = s}

local instance coordWithSumFintype (D M : ℕ) [NeZero M] (s : ZMod M) :
    Fintype (coordWithSum D M s) := by
  classical
  exact Fintype.ofFinite _

def extendCoord (n M : ℕ) (s : ZMod M) (f : Fin n → ZMod M) : Fin (n + 1) → ZMod M :=
  Fin.snoc f (s - ∑ i, f i)

lemma coordSum_extendCoord (n M : ℕ) (s : ZMod M) (f : Fin n → ZMod M) :
    coordSum (extendCoord n M s f) = s := by
  unfold coordSum extendCoord
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  abel_nf

def coordWithSumSuccEquiv (n M : ℕ) (s : ZMod M) :
    coordWithSum (n + 1) M s ≃ (Fin n → ZMod M) where
  toFun x i := x.1 (Fin.castSucc i)
  invFun f := ⟨extendCoord n M s f, coordSum_extendCoord n M s f⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ by simp [extendCoord]) i
    simp only [extendCoord, Fin.snoc_last]
    change s - (∑ j, x.1 (Fin.castSucc j)) = x.1 (Fin.last n)
    have hx := x.2
    unfold coordSum at hx
    rw [Fin.sum_univ_castSucc] at hx
    symm
    apply eq_sub_of_add_eq
    rwa [add_comm]
  right_inv f := by
    funext i
    simp [extendCoord]

lemma card_coordWithSum_succ (n M : ℕ) [NeZero M] (s : ZMod M) :
    Fintype.card (coordWithSum (n + 1) M s) = M ^ n := by
  rw [Fintype.card_congr (coordWithSumSuccEquiv n M s), Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

lemma card_coordWithSum (D M : ℕ) [NeZero M] (s : ZMod M) (hD : 0 < D) :
    Fintype.card (coordWithSum D M s) = M ^ (D - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  simpa using card_coordWithSum_succ n M s

def vertexEquiv (D M : ℕ) : Vertex D M ≃ Σ tag, coordWithSum D M (layerSum D M tag) where
  toFun v := ⟨v.tag, v.coord, v.sum_eq⟩
  invFun v := ⟨v.1, v.2.1, v.2.2⟩
  left_inv v := by
    rcases v with ⟨tag, x, hx⟩
    rfl
  right_inv v := by
    rcases v with ⟨tag, x, hx⟩
    rfl

local instance layerTagFintype : Fintype LayerTag where
  elems := {.A, .B, .D}
  complete := by
    intro x
    cases x <;> simp

local instance vertexFintype (D M : ℕ) [NeZero M] : Fintype (Vertex D M) :=
  Fintype.ofEquiv _ (vertexEquiv D M).symm

lemma card_vertex (D M : ℕ) [NeZero M] (hD : 0 < D) :
    Fintype.card (Vertex D M) = 3 * M ^ (D - 1) := by
  rw [Fintype.card_congr (vertexEquiv D M), Fintype.card_sigma]
  have h (tag : LayerTag) : Fintype.card (coordWithSum D M (layerSum D M tag)) = M ^ (D - 1) :=
    card_coordWithSum D M _ hD
  simp_rw [h]
  simp [show Fintype.card LayerTag = 3 from rfl, Nat.mul_comm]

lemma card_s0696Vertex (D : ℕ) (hD : 0 < D) :
    Fintype.card (Vertex D (2 * D + 1)) = 3 * (2 * D + 1) ^ (D - 1) := by
  exact @card_vertex D (2 * D + 1) ⟨by omega⟩ hD

lemma card_s0696Graph_vertex (D : ℕ) (hD : 3 ≤ D) :
    Fintype.card (Vertex D (2 * D + 1)) = 3 * (2 * D + 1) ^ (D - 1) :=
  card_s0696Vertex D (by omega)

end

end KiwiLean.S0696
