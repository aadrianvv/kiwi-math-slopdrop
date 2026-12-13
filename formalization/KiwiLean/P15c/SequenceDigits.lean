module

public import KiwiLean.P15c.Sequence
public import KiwiLean.P15c.Append

/-!
The appended coordinate of a digital sequence. A linear projection onto
the input digit numbered m-r is read at output position r.
-/
@[expose] public section
namespace KiwiLean.P15c
open Finset
noncomputable section

variable {F : Type} [Field F] {m d q : ℕ}

/-- Encode the low m input digits as an index, with the input digit at
position zero the least significant. -/
def inputIndex (τ : ℕ → F ≃ Fin q) (m : ℕ) : (Fin m → F) ≃ Fin (q^m) :=
  (Equiv.piCongrRight (β₁ := fun _ : Fin m ↦ F) (β₂ := fun _ ↦ Fin q)
    (fun i ↦ τ i.val)).trans finFunctionFinEquiv

omit [Field F] in
lemma inputIndex_val (τ : ℕ → F ≃ Fin q) (x : Fin m → F) :
    (inputIndex τ m x).val = ∑ i : Fin m, (τ i.val (x i)).val * q^i.val :=
  finFunctionFinEquiv_apply (fun i ↦ τ i.val (x i))

/-- The extra output digit uses the inverse coding of the corresponding
input digit, so all input relabelings are accounted for. -/
def appendedDigits (σ : (Fin d × ℕ) → F ≃ Fin q) (τ : ℕ → F ≃ Fin q) (m : ℕ)
    (p : Fin (d+1) × ℕ) : F ≃ Fin q :=
  Fin.snoc (α := fun _ ↦ F ≃ Fin q) (fun j ↦ σ (j,p.2)) (τ (m-p.2)) p.1

variable (C : Fin d → ℕ → ℕ → F) (σ : (Fin d × ℕ) → F ≃ Fin q) (τ : ℕ → F ≃ Fin q)

lemma appended_castSucc (x : Fin m → F) (j : Fin d) :
    digitalPoint m (appendedForms C m) (appendedDigits σ τ m) x j.castSucc =
      digitalPoint m (seqForms C m) σ x j := by
  simp [digitalPoint, appendedDigits]

/-- The output digits in the final coordinate give the exact index divided by q^m. -/
lemma appended_last [NeZero q] (x : Fin m → F) :
    digitalPoint m (appendedForms C m) (appendedDigits σ τ m) x (Fin.last d) =
      (inputIndex τ m x).val / (q:ℝ)^m := by
  unfold digitalPoint trunc
  rw [appendedForms_last, inputIndex_val]
  push_cast
  rw [div_eq_mul_inv, sum_mul]
  let i (r : ℕ) (hr : r ∈ Ico 1 (m+1)) : Fin m := ⟨m-r, by have := mem_Ico.mp hr; omega⟩
  refine sum_bij i (fun r _ ↦ mem_univ _) ?_ ?_ ?_
  · intro r hr t ht h
    have := congrArg Fin.val h
    simp only [i] at this
    have := mem_Ico.mp hr
    have := mem_Ico.mp ht
    omega
  · intro j _
    refine ⟨m-j.val, mem_Ico.mpr (by omega), Fin.ext ?_⟩
    exact Nat.sub_sub_self j.isLt.le
  · intro r hr
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hr
    have h₂' : r ≤ m := Nat.le_of_lt_succ h₂
    simp only [appendedDigits, Fin.snoc_last, highForm_apply F h₁ h₂', i]
    have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity),
      mul_assoc, ← pow_add, Nat.sub_add_cancel h₂']

/-- The digit model for a digital sequence, including the endpoint case
where the infinite remainder is exactly q^(-m). -/
def SequenceDigits (P : ℕ → Fin d → ℝ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → F) (j : Fin d),
    digitalPoint m (seqForms C m) σ x j ≤ P (inputIndex τ m x).val j ∧
    P (inputIndex τ m x).val j ≤ digitalPoint m (seqForms C m) σ x j + 1/(q:ℝ)^m

variable [NeZero q]

/-- The lifted sequence points satisfy the exact digit bounds for the
appended digital net. -/
theorem SequenceDigits.lift {P : ℕ → Fin d → ℝ} (h : SequenceDigits C σ τ P) (m : ℕ)
    (x : Fin m → F) (j : Fin (d+1)) :
    digitalPoint m (appendedForms C m) (appendedDigits σ τ m) x j ≤
      withIndex P (inputIndex τ m) x j ∧
    withIndex P (inputIndex τ m) x j ≤
      digitalPoint m (appendedForms C m) (appendedDigits σ τ m) x j + 1/(q:ℝ)^m := by
  induction j using Fin.lastCases with
  | last =>
    rw [appended_last]
    simp only [withIndex, Fin.snoc_last, Nat.cast_pow, le_refl, true_and]
    exact le_add_of_nonneg_right (by positivity)
  | cast j =>
    rw [appended_castSucc]
    simpa only [withIndex, Fin.snoc_castSucc] using h m x j

omit [Field F] in
lemma withIndex_lt_one {P : ℕ → Fin d → ℝ} (hp : ∀ i j, P i j < 1)
    (m : ℕ) (x : Fin m → F) (j : Fin (d+1)) :
    withIndex P (inputIndex τ m) x j < 1 := by
  induction j using Fin.lastCases with
  | last =>
    simp only [withIndex, Fin.snoc_last]
    have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    rw [Nat.cast_pow, div_lt_one (by positivity)]
    exact_mod_cast (inputIndex τ m x).isLt
  | cast j => simpa only [withIndex, Fin.snoc_castSucc] using hp (inputIndex τ m x).val j

/-- Lift a bound on every prefix up to q^m to the truncated digital net. -/
theorem sequence_transfer [Fintype F] {P : ℕ → Fin d → ℝ} (hd : SequenceDigits C σ τ P)
    (hp : ∀ i j, P i j < 1) (m : ℕ) {D : ℝ}
    (h : ∀ n ≤ q^m, StarBound (fun i : Fin n ↦ P i.val) n D) :
    StarBound (digitalPoint m (appendedForms C m) (appendedDigits σ τ m))
      ((q:ℝ)^m) (D + 1 + ((d+1:ℕ):ℝ)) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he := starBound_withIndex P (inputIndex τ m) (pow_pos (NeZero.pos q) m) h
  rw [Nat.cast_pow] at he
  exact he.truncate (pow_pos hq m) (withIndex_lt_one τ hp m)
    (fun x j ↦ (SequenceDigits.lift C σ τ hd m x j).1) (fun x j ↦ (SequenceDigits.lift C σ τ hd m x j).2)

end
end KiwiLean.P15c
