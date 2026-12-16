import KiwiLean.R412.MidpointTree
import Mathlib.Data.Fintype.Sigma

/-!
# R412: the unweighted replacement graph for an integer demand

Use floor(m p) + 1 in place of ceil(m p). It gives the same lower
demand bound and the same cap of 4m unweighted edges. The enumeration
of those edges is complete and has no duplicates.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Stretch
open SimpleGraph Finset

variable {X J K : Type*}

namespace Midpoints

variable (M : Midpoints X K)

def enumeration : Edges M.graph (K × Bool) where
  src j := .inl (if j.2 then M.left j.1 else M.right j.1)
  dst j := .inr j.1
  adj := by
    rintro ⟨k,b⟩
    cases b
    · exact M.right_adj k
    · exact M.left_adj k
  covers := by
    rintro (x|k) (y|l) h
    · exact False.elim h
    · change x = M.left l ∨ x = M.right l at h
      rcases h with rfl|rfl
      · exact ⟨(l,true),.inl ⟨rfl,rfl⟩⟩
      · exact ⟨(l,false),.inl ⟨rfl,rfl⟩⟩
    · change y = M.left k ∨ y = M.right k at h
      rcases h with rfl|rfl
      · exact ⟨(k,true),.inr ⟨rfl,rfl⟩⟩
      · exact ⟨(k,false),.inr ⟨rfl,rfl⟩⟩
    · exact False.elim h

theorem once : Function.Injective (fun j => s(M.enumeration.src j,M.enumeration.dst j)) := by
  rintro ⟨k,b⟩ ⟨l,c⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,_⟩
  · have he : k = l := Sum.inr.inj h₂
    subst l
    cases b <;> cases c <;> simp [enumeration,M.ne k,Ne.symm (M.ne k)] at *
  · exact Sum.inl_ne_inr h₁ |>.elim

theorem total_stretch [Fintype K] (Q : SimpleGraph (X ⊕ K)) :
    ∑ j, Q.dist (M.enumeration.src j) (M.enumeration.dst j) = ∑ k, M.stretch Q k := by
  rw [Fintype.sum_prod_type]
  simp [enumeration,stretch]

end Midpoints

variable [Fintype J] {G : SimpleGraph X}

/-- Number of private intermediate vertices assigned to an edge. -/
def copies (w : J → ℕ) (j : J) := Fintype.card J * w j / (∑ i, w i) + 1

abbrev Fresh (w : J → ℕ) := Σ j : J, Fin (copies w j)

theorem copies_pos (w : J → ℕ) (j : J) : 0 < copies w j := Nat.succ_pos _

def expand (E : Edges G J) (w : J → ℕ) : Midpoints X (Fresh w) where
  left k := E.src k.1
  right k := E.dst k.1
  ne k := (E.adj k.1).ne

theorem expand_connected (hg : G.Connected) (E : Edges G J) (w : J → ℕ) :
    (expand E w).graph.Connected := by
  refine (expand E w).connected hg ?_
  intro x y h
  obtain ⟨j,hj⟩ := E.covers x y h
  exact ⟨⟨j,⟨0,copies_pos w j⟩⟩,Sym2.eq_iff.mpr hj⟩

theorem expand_sub (E : Edges G J) {w : J → ℕ} {Q : SimpleGraph (X ⊕ Fresh w)}
    (hQ : Q ≤ (expand E w).graph) : suppress Q ≤ G :=
  (expand E w).sub hQ (fun k => E.adj k.1)

variable [Nonempty J] {w : J → ℕ}

theorem fresh_bound (hw : ∀ j, 0 < w j) : Fintype.card (Fresh w) ≤ 2*Fintype.card J := by
  let m := Fintype.card J
  let z := ∑ j, w j
  have hz : 0 < z := sum_pos (fun i _ => hw i) univ_nonempty
  have hh : ∑ j, m*w j/z ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [sum_mul]
    exact (sum_le_sum (s := univ) (fun j _ => Nat.div_mul_le_self (m*w j) z)).trans
      (by rw [← mul_sum])
  rw [Fintype.card_sigma]
  have he : (∑ j, Fintype.card (Fin (copies w j))) = ∑ j, copies w j :=
    sum_congr rfl fun j _ => Fintype.card_fin _
  rw [he]
  simp [copies,sum_add_distrib]
  rw [two_mul]
  exact Nat.add_le_add_right hh _

theorem expanded_edges (hw : ∀ j, 0 < w j) :
    Fintype.card (Fresh w × Bool) ≤ 4*Fintype.card J := by
  rw [Fintype.card_prod,Fintype.card_bool]
  have := fresh_bound hw
  omega

end KiwiLean.R412.Stretch
