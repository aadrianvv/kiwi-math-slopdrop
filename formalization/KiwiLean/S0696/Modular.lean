module

public import KiwiLean.S0696.UniqueSums
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

namespace KiwiLean.S0696

open scoped BigOperators

noncomputable section

variable {D M : ℕ}

def modVec (M : ℕ) (x : Fin D → ℤ) (j : Fin D) : ZMod M := (x j : ZMod M)

def permVecMod (M : ℕ) (σ : Equiv.Perm (Fin D)) : Fin D → ZMod M := modVec M (permVec σ)

lemma modVec_add (x y : Fin D → ℤ) :
    modVec M (x + y) = modVec M x + modVec M y := by
  funext j
  simp [modVec]

lemma intCast_ne_zero_of_abs_lt' {q : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hlt : |z| < (q : ℤ)) : (z : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  apply hz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  rw [Int.natAbs_natCast, ← Int.natAbs_abs z]
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (abs_nonneg z) hlt

lemma modVec_eq_iff_of_abs_lt (x y : Fin D → ℤ)
    (h : ∀ j, |x j - y j| < (M : ℤ)) : modVec M x = modVec M y ↔ x = y := by
  constructor
  · intro hmod
    funext j
    have hj := congrFun hmod j
    change (x j : ZMod M) = (y j : ZMod M) at hj
    have hz : ((x j - y j : ℤ) : ZMod M) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      exact hj
    by_contra hne
    exact (intCast_ne_zero_of_abs_lt' (sub_ne_zero.mpr hne) (h j)) hz
  · rintro rfl
    rfl

lemma permVec_bounds (σ : Equiv.Perm (Fin D)) (j : Fin D) :
    1 ≤ permVec σ j ∧ permVec σ j ≤ D := by
  have h := (σ j).isLt
  unfold permVec
  omega

lemma permVec_add_bounds (σ τ : Equiv.Perm (Fin D)) (j : Fin D) :
    2 ≤ (permVec σ + permVec τ) j ∧ (permVec σ + permVec τ) j ≤ 2 * D := by
  have hσ := permVec_bounds σ j
  have hτ := permVec_bounds τ j
  simp only [Pi.add_apply]
  omega

lemma permVec_add_sub_abs_lt (σ τ β γ : Equiv.Perm (Fin D)) (j : Fin D) :
    |(permVec σ + permVec τ) j - (permVec β + permVec γ) j| < ((2 * D + 1 : ℕ) : ℤ) := by
  have h₁ := permVec_add_bounds σ τ j
  have h₂ := permVec_add_bounds β γ j
  rw [abs_lt]
  simp only [Pi.add_apply] at h₁ h₂ ⊢
  constructor <;> omega

lemma modVec_permVec_add_eq_iff (σ τ β γ : Equiv.Perm (Fin D)) :
    modVec (2 * D + 1) (permVec σ + permVec τ) =
      modVec (2 * D + 1) (permVec β + permVec γ) ↔
    permVec σ + permVec τ = permVec β + permVec γ := by
  exact modVec_eq_iff_of_abs_lt _ _ (permVec_add_sub_abs_lt σ τ β γ)

lemma permVecMod_add_eq_iff (σ τ β γ : Equiv.Perm (Fin D)) :
    permVecMod (2 * D + 1) σ + permVecMod (2 * D + 1) τ =
      permVecMod (2 * D + 1) β + permVecMod (2 * D + 1) γ ↔
    permVec σ + permVec τ = permVec β + permVec γ := by
  simp only [permVecMod, ← modVec_add]
  exact modVec_permVec_add_eq_iff σ τ β γ

lemma permVec_perm_injective : Function.Injective (fun σ : Equiv.Perm (Fin D) ↦ permVec σ) := by
  intro σ τ h
  apply Equiv.ext
  intro j
  apply Fin.ext
  have hj := congrFun h j
  unfold permVec at hj
  have hj' := add_right_cancel hj
  exact_mod_cast hj'

lemma unique_sum_mod_of_normalSwap {σ τ β γ : Equiv.Perm (Fin D)}
    (hbc : NormalSwap (permVec β) (permVec γ))
    (hsum : permVecMod (2 * D + 1) σ + permVecMod (2 * D + 1) τ =
      permVecMod (2 * D + 1) β + permVecMod (2 * D + 1) γ) :
    (σ = β ∧ τ = γ) ∨ (σ = γ ∧ τ = β) := by
  have hs := (permVecMod_add_eq_iff σ τ β γ).mp hsum
  rcases unique_sum_of_normalSwap ⟨σ, rfl⟩ ⟨τ, rfl⟩ ⟨β, rfl⟩ ⟨γ, rfl⟩ hbc hs with h | h
  · exact Or.inl ⟨permVec_perm_injective h.1, permVec_perm_injective h.2⟩
  · exact Or.inr ⟨permVec_perm_injective h.1, permVec_perm_injective h.2⟩

lemma unique_sum_mod_of_skipCycle {σ τ β γ : Equiv.Perm (Fin D)}
    (hbc : SkipCycle (permVec β) (permVec γ))
    (hsum : permVecMod (2 * D + 1) σ + permVecMod (2 * D + 1) τ =
      permVecMod (2 * D + 1) β + permVecMod (2 * D + 1) γ) :
    (σ = β ∧ τ = γ) ∨ (σ = γ ∧ τ = β) := by
  have hs := (permVecMod_add_eq_iff σ τ β γ).mp hsum
  rcases unique_sum_of_skipCycle ⟨σ, rfl⟩ ⟨τ, rfl⟩ ⟨β, rfl⟩ ⟨γ, rfl⟩ hbc hs with h | h
  · exact Or.inl ⟨permVec_perm_injective h.1, permVec_perm_injective h.2⟩
  · exact Or.inr ⟨permVec_perm_injective h.1, permVec_perm_injective h.2⟩

def coordSum (x : Fin D → ZMod M) : ZMod M := ∑ j, x j

def permSum (D M : ℕ) : ZMod M := ∑ j : Fin D, ((j.val + 1 : ℤ) : ZMod M)

lemma coordSum_permVecMod (σ : Equiv.Perm (Fin D)) :
    coordSum (permVecMod M σ) = permSum D M := by
  unfold coordSum permVecMod modVec permSum permVec
  exact Equiv.sum_comp σ (fun j : Fin D ↦ ((j.val + 1 : ℤ) : ZMod M))

lemma coordSum_add (x y : Fin D → ZMod M) :
    coordSum (x + y) = coordSum x + coordSum y := by
  unfold coordSum
  exact Finset.sum_add_distrib

inductive LayerTag where
  | A
  | B
  | D
  deriving DecidableEq

def layerSum (D M : ℕ) : LayerTag → ZMod M
  | .A => 0
  | .B => permSum D M
  | .D => 2 * permSum D M

structure Vertex (D M : ℕ) where
  tag : LayerTag
  coord : Fin D → ZMod M
  sum_eq : coordSum coord = layerSum D M tag

def tripartiteAdj (B : Finset (Equiv.Perm (Fin D))) (C : Finset (Fin D → ZMod M))
    (v w : Vertex D M) : Prop :=
  match v.tag, w.tag with
  | .A, .B => ∃ b ∈ B, w.coord = v.coord + permVecMod M b
  | .B, .A => ∃ b ∈ B, v.coord = w.coord + permVecMod M b
  | .B, .D => ∃ b ∈ B, w.coord = v.coord + permVecMod M b
  | .D, .B => ∃ b ∈ B, v.coord = w.coord + permVecMod M b
  | .A, .D => ∃ c ∈ C, w.coord = v.coord + c
  | .D, .A => ∃ c ∈ C, v.coord = w.coord + c
  | _, _ => False

def tripartiteGraph (B : Finset (Equiv.Perm (Fin D))) (C : Finset (Fin D → ZMod M)) :
    SimpleGraph (Vertex D M) where
  Adj := tripartiteAdj B C
  symm := ⟨by
    intro v w h
    rcases v with ⟨tv, x, hx⟩
    rcases w with ⟨tw, y, hy⟩
    cases tv <;> cases tw <;> simp_all [tripartiteAdj]⟩
  loopless := ⟨by
    intro v h
    rcases v with ⟨tv, x, hx⟩
    cases tv <;> simp [tripartiteAdj] at h⟩

end

end KiwiLean.S0696
