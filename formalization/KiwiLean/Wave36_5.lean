import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.Perm.Basic

/-! Wave 36.5, rigidity after the spectral equality step. A permutation sends labels
to their positions, numbered from zero. A position-linear map with all adjacent
edge lengths one has the full distance matrix of the normalized permutohedron.
The argument even uses only swaps of the first two positions, with all possible
labelings. The spectral assertion that every optimal map has this form and unit
edges, and the optimal distortion, are separate parts of the source proof. -/

namespace KiwiLean.Wave36_5

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

private def pos (p : Equiv.Perm (Fin n)) (i : Fin n) : ℝ := (p i).val

private theorem simplex_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (unit : ∀ i j, i ≠ j → ‖v i - v j‖ = 1)
    (w : ι → ℝ) (hw : ∑ i, w i = 0) :
    ‖∑ i, w i • v i‖ ^ 2 = (∑ i, (w i)^2) / 2 := by
  have h := inner_sum_smul_sum_smul_of_sum_eq_zero v hw v hw
  rw [real_inner_self_eq_norm_sq] at h
  have term (i j : ι) : w i * w j * (‖v i - v j‖ * ‖v i - v j‖) =
      w i * w j - (if j = i then w i ^ 2 else 0) := by
    by_cases e : j = i
    · subst j; simp [sq]
    · simp [e, unit i j (Ne.symm e)]
  simpa [term, Finset.sum_sub_distrib, ← Finset.mul_sum, hw] using h

/-- Realize any two distinct labels at any two specified distinct positions. -/
private theorem place {α : Type*} [DecidableEq α] {i j u v : α} (hij : i ≠ j)
    (huv : u ≠ v) : ∃ p : Equiv.Perm α, p i = u ∧ p j = v := by
  let s := Equiv.swap i u
  have hsi : s i = u := Equiv.swap_apply_left ..
  have hsj : u ≠ s j := by rw [← hsi]; exact s.injective.ne hij
  exact ⟨s.trans (Equiv.swap (s j) v), by simp [hsi, Equiv.swap_apply_of_ne_of_ne hsj huv],
    by simp⟩

/-- A position-coordinate expansion with unit edges has exactly the normalized
standard orbit distance on every pair, in any real inner product space. -/
theorem position_rigidity (hn : 2 ≤ n) (f : Equiv.Perm (Fin n) → E)
    (offset : E) (v : Fin n → E)
    (expansion : ∀ p, f p = offset + ∑ i, ((p i).val : ℝ) • v i)
    (unitEdge : ∀ p, ‖f (p.trans (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)) - f p‖ = 1)
    (p q : Equiv.Perm (Fin n)) :
    ‖f p - f q‖ ^ 2 = (∑ i, (((p i).val : ℝ) - (q i).val)^2) / 2 := by
  have diff (r s : Equiv.Perm (Fin n)) :
      f r - f s = ∑ i, (pos r i - pos s i) • v i := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, pos]
    rw [expansion r, expansion s, add_sub_add_left_eq_sub]
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z, o] at this
  have hv (i j : Fin n) (hij : i ≠ j) : ‖v i - v j‖ = 1 := by
    obtain ⟨r, hi, hj⟩ := place hij hzo
    let s := r.trans (Equiv.swap z o)
    have term (k : Fin n) : (pos s k - pos r k) • v k =
        (if k = i then v i else 0) - (if k = j then v j else 0) := by
      by_cases ki : k = i
      · subst k; simp [s, pos, hi, hij, z, o]
      by_cases kj : k = j
      · subst k; simp [s, pos, hj, ki, z, o]
      have hz : r k ≠ z := hi ▸ r.injective.ne ki
      have ho : r k ≠ o := hj ▸ r.injective.ne kj
      simp [s, pos, Equiv.swap_apply_of_ne_of_ne hz ho, ki, kj]
    have he : ‖f s - f r‖ = 1 := unitEdge r
    simpa [diff, term, Finset.sum_sub_distrib] using he
  rw [diff]
  apply simplex_norm v hv
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ((Equiv.sum_comp p (fun i => (i.val : ℝ))).trans
    (Equiv.sum_comp q (fun i => (i.val : ℝ))).symm)

#print axioms position_rigidity

end KiwiLean.Wave36_5
