module

public import KiwiLean.P15c.Append

/-! Quality of the net obtained by adjoining the input index, §5. -/

@[expose] public section
namespace KiwiLean.P15c
open Finset Module
noncomputable section

variable {F : Type} [Field F] {d m n l t : ℕ}

private def pad (m : ℕ) (x : Fin n → F) (i : Fin m) :=
  if h : i.val < n then x ⟨i.val, h⟩ else 0

/-- Setting the highest digits to zero recovers the smaller leading matrix. -/
private theorem seq_pad (C : Fin d → ℕ → ℕ → F) (hn : n ≤ m)
    (j : Fin d) (r : ℕ) (x : Fin n → F) :
    seqForms C m j r (pad m x) = seqForms C n j r x := by
  rw [seqForms_apply, seqForms_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
  · intro i hi
    have h : ¬ i.val < n := fun h => hi ⟨⟨i.val,h⟩, rfl⟩
    simp [pad,h]
  · intro i
    simp [pad]

private theorem high_pad (hl : l ≤ m) (x : Fin (m-l) → F) (r : Fin l) :
    highForm F m (r.val+1) (pad m x) = 0 := by
  rw [highForm_apply F (Nat.succ_pos _) (by omega)]
  exact dite_eq_right (by dsimp; omega)

/-- Read off one coefficient at a time by evaluating on the corresponding
unit vector in the high input positions. -/
private theorem high_independent (hl : l ≤ m) :
    LinearIndependent F (fun r : Fin l => highForm F m (r.val+1)) := by
  let i (r : Fin l) : Fin m := ⟨m - (r.val+1), by omega⟩
  have inj : Function.Injective i := by
    intro r r' he
    have := congrArg Fin.val he
    dsimp [i] at this
    exact Fin.ext (by omega)
  apply Fintype.linearIndependent_iff.mpr
  intro g hg r
  let x : Fin m → F := Pi.single (i r) 1
  have e := DFunLike.congr_fun hg x
  rw [LinearMap.sum_apply, LinearMap.zero_apply] at e
  have happly (k : Fin l) : highForm F m (k.val+1) x = x (i k) :=
    highForm_apply F (Nat.succ_pos _) (by omega) x
  simp only [LinearMap.smul_apply, happly, smul_eq_mul] at e
  rw [sum_eq_single r, show x (i r) = 1 from Pi.single_eq_same _ _, mul_one] at e
  · exact e
  · intro k _ hkr
    rw [show x (i k) = 0 from Pi.single_eq_of_ne (inj.ne hkr) _, mul_zero]
  · simp

/-- Delete the high columns used by the index coordinate. The sequence
hypothesis at the remaining number of columns kills all spatial coefficients,
then independence of the high projections kills the remaining coefficients. -/
theorem appended_quality (C : Fin d → ℕ → ℕ → F)
    (hc : ∀ n : ℕ, PrefixIndependent F (seqForms C n) n t) (m : ℕ) :
    PrefixIndependent F (appendedForms C m) m t := by
  intro a ha
  rw [Fin.sum_univ_castSucc] at ha
  let l := a (Fin.last d)
  let b (j : Fin d) := a j.castSucc
  have hl : l ≤ m := by unfold l; omega
  have hb : ∑ j, b j ≤ m - l - t := by unfold b l; omega
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  rw [Fintype.sum_sigma, Fin.sum_univ_castSucc] at hg
  simp only [appendedForms_castSucc, appendedForms_last] at hg
  have hg' (j : Fin d) (k : Fin (b j)) : g ⟨j.castSucc,k⟩ = 0 := by
    let f (p : (i : Fin d) × Fin (b i)) := g ⟨p.1.castSucc,p.2⟩
    refine Fintype.linearIndependent_iff.mp (hc (m-l) b hb) f ?_ ⟨j,k⟩
    rw [Fintype.sum_sigma]
    apply LinearMap.ext
    intro x
    have e := DFunLike.congr_fun hg (pad m x)
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, high_pad hl,
      smul_zero, sum_const_zero, add_zero, seq_pad C (Nat.sub_le m l), LinearMap.zero_apply] at e
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
    exact e
  have hg'' (k : Fin l) : g ⟨Fin.last d,k⟩ = 0 := by
    apply Fintype.linearIndependent_iff.mp (high_independent (F := F) hl)
      (fun r => g ⟨Fin.last d,r⟩) _ k
    simpa only [hg', zero_smul, sum_const_zero, zero_add] using hg
  rintro ⟨i,k⟩
  revert k
  exact Fin.lastCases (motive := fun i => ∀ k : Fin (a i), g ⟨i,k⟩ = 0) hg'' hg' i

end
end KiwiLean.P15c
