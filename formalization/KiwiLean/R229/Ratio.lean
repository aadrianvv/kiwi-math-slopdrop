import KiwiLean.R229.Support
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# R229: the truncated drops are symmetric in the coordinates

The drops `D_V` of a box depend only on the box, not on the order in which the coordinates are listed.
This file records that symmetry (`p_perm`, `nint_perm`, `D_perm`).  It is what the remaining step of
Lemma 4 (4) needs in order to apply the single-coordinate ratio comparison `D_ratio_pair` at an arbitrary
coordinate; see `formalization/R229-SCOPE.md`.
-/

set_option maxHeartbeats 1000000

namespace KiwiLean.R229
open Finset

variable {r : ℕ}

/-- Reindexing a sum over `univ` along a permutation does not change it. -/
theorem sum_perm (σ : Equiv.Perm (Fin r)) (g : Fin r → ℤ) :
    (∑ i, g (σ i)) = ∑ i, g i :=
  Equiv.sum_comp σ g

/-- The rank numbers are symmetric in the coordinates. -/
theorem p_perm (σ : Equiv.Perm (Fin r)) (V : Fin r → ℕ) (k : ℤ) :
    p (fun i => V (σ i)) k = p V k := by
  classical
  let emb : (Fin r → ℕ) ↪ (Fin r → ℕ) :=
    ⟨fun u i => u (σ i), fun u v huv => by
      funext i
      have := congrFun huv (σ.symm i)
      simpa using this⟩
  have hdeg : ∀ u : Fin r → ℕ, (∑ i, (((emb u) i : ℕ) : ℤ)) = ∑ i, (u i : ℤ) := by
    intro u
    exact sum_perm σ (fun i => (u i : ℤ))
  have hmap : box (fun i => V (σ i)) = (box V).map emb := by
    ext v
    simp only [mem_box, Finset.mem_map]
    constructor
    · intro h
      refine ⟨fun j => v (σ.symm j), ?_, ?_⟩
      · intro i
        simpa using h (σ.symm i)
      · funext i
        exact congrArg v (Equiv.symm_apply_apply σ i)
    · rintro ⟨u, hu, hvu⟩ i
      rw [← hvu]
      exact hu (σ i)
  have hfilt : (box (fun i => V (σ i))).filter (fun v => ∑ i, (v i : ℤ) = k)
      = ((box V).filter (fun u => ∑ i, (u i : ℤ) = k)).map emb := by
    rw [hmap]
    ext v
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hk⟩
      exact ⟨u, ⟨hu, by rw [← hdeg u]; exact hk⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hk⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, by rw [hdeg u]; exact hk⟩
  rw [p, p, hfilt, Finset.card_map]

/-- The total degree is symmetric in the coordinates. -/
theorem nint_perm (σ : Equiv.Perm (Fin r)) (V : Fin r → ℕ) :
    nint (fun i => V (σ i)) = nint V := by
  rw [nint, nint, deg, deg]
  have h : ((∑ i, V (σ i) : ℕ) : ℤ) = ((∑ i, V i : ℕ) : ℤ) := by
    push_cast
    exact sum_perm σ (fun i => (V i : ℤ))
  rw [h]

/-- The truncated drops are symmetric in the coordinates. -/
theorem D_perm (σ : Equiv.Perm (Fin r)) (V : Fin r → ℕ) (k : ℤ) :
    D (fun i => V (σ i)) k = D V k := by
  have h3 : (fun m => rdrop (fun i => V (σ i)) m) = fun m => rdrop V m := by
    funext m
    rw [rdrop, rdrop, p_perm σ V m, p_perm σ V (m + 1)]
  rw [D, D, nint_perm σ V, show rdrop (fun i => V (σ i)) k = rdrop V k from congrFun h3 k]

/-! ### Axiom audit -/

#print axioms KiwiLean.R229.p_perm
#print axioms KiwiLean.R229.nint_perm
#print axioms KiwiLean.R229.D_perm

end KiwiLean.R229
