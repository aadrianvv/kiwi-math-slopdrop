import KiwiLean.R229.Assembly
import KiwiLean.R229.Chain
import Mathlib.Tactic

namespace KiwiLean.R229

variable {r : ℕ}

def cap (A B : Fin r → ℕ) : Fin r → ℕ := fun i => min (A i) (B i)

noncomputable def hseq (A B : Fin r → ℕ) (k : ℤ) : ℤ :=
  p A k + p B k - p (cap A B) k

noncomputable def dropSum (A B : Fin r → ℕ) (k : ℤ) : ℤ := D A k + D B k

noncomputable def upperResidual (A B : Fin r → ℕ) (k : ℤ) : ℤ :=
  dropSum A B k - D (cap A B) k

theorem cap_le_left (A B : Fin r → ℕ) (i : Fin r) : cap A B i ≤ A i := by
  exact min_le_left _ _

theorem cap_le_right (A B : Fin r → ℕ) (i : Fin r) : cap A B i ≤ B i := by
  exact min_le_right _ _

theorem nint_cap_le_left (A B : Fin r → ℕ) : nint (cap A B) ≤ nint A := by
  exact nint_mono (cap_le_left A B)

theorem nint_cap_le_right (A B : Fin r → ℕ) : nint (cap A B) ≤ nint B := by
  exact nint_mono (cap_le_right A B)

theorem p_step_le_of_not_lower {V : Fin r → ℕ} {k : ℤ}
    (h : ¬2 * k + 2 ≤ nint V) : p V (k + 1) ≤ p V k := by
  by_cases hu : 2 * k ≥ nint V
  · have hg := p_gain_upper (V := V) hu
    have hd := D_nonneg r V k
    linarith
  · have heq : 2 * k + 1 = nint V := by omega
    have hs := p_symm V (k + 1)
    have hidx : nint V - (k + 1) = k := by omega
    rw [hidx] at hs
    exact hs.le

theorem hseq_strict_lower {A B : Fin r → ℕ} (hAB : nint A = nint B) {k : ℤ}
    (hk : 2 * k + 2 ≤ nint A)
    (hS : p A k + p B k < p A (k + 1) + p B (k + 1)) :
    hseq A B k < hseq A B (k + 1) := by
  let C := cap A B
  have hCA : ∀ i, C i ≤ A i := cap_le_left A B
  have hCB : ∀ i, C i ≤ B i := cap_le_right A B
  by_cases hC : 2 * k + 2 ≤ nint C
  · have gA := p_gain_lower (V := A) hk
    have gB := p_gain_lower (V := B) (k := k) (by rw [← hAB]; exact hk)
    have gC := p_gain_lower (V := C) hC
    have hBA : nint B = nint A := hAB.symm
    rw [hBA] at gB
    have hDA := D_mono r A C hCA (nint C - k - 1)
    have hDB := D_mono r B C hCB (nint C - k - 1)
    have hshiftA : nint C - k - 1 + (nint A - nint C) = nint A - k - 1 := by ring
    have hshiftB : nint C - k - 1 + (nint B - nint C) = nint A - k - 1 := by
      rw [hBA]
      ring
    rw [hshiftA] at hDA
    rw [hshiftB] at hDB
    change p A k + p B k - p C k < p A (k + 1) + p B (k + 1) - p C (k + 1)
    linarith
  · have hCstep : p C (k + 1) ≤ p C k := p_step_le_of_not_lower hC
    change p A k + p B k - p C k < p A (k + 1) + p B (k + 1) - p C (k + 1)
    linarith

theorem hseq_upper_step {A B : Fin r → ℕ} (hAB : nint A = nint B) {k : ℤ}
    (hk : 2 * k ≥ nint A) :
    hseq A B k - hseq A B (k + 1) = upperResidual A B k := by
  let C := cap A B
  have hC : 2 * k ≥ nint C := by
    dsimp [C]
    have hle := nint_cap_le_left A B
    omega
  have gA := p_gain_upper (V := A) hk
  have gB := p_gain_upper (V := B) (k := k) (by rw [← hAB]; exact hk)
  have gC := p_gain_upper (V := C) hC
  change p A k + p B k - p C k - (p A (k + 1) + p B (k + 1) - p C (k + 1)) = _
  rw [upperResidual, dropSum]
  change _ = D A k + D B k - D C k
  linarith

theorem D_ratio_dropSum {A B : Fin r → ℕ}
    (hCA : ∀ i, cap A B i ≤ A i) (hCB : ∀ i, cap A B i ≤ B i) {k ℓ : ℤ}
    (hk : k ≤ ℓ) :
    D (cap A B) ℓ * dropSum A B k ≤ D (cap A B) k * dropSum A B ℓ := by
  have hA := D_ratio_nested (cap A B) A hCA hk
  have hB := D_ratio_nested (cap A B) B hCB hk
  rw [dropSum, dropSum]
  calc
    D (cap A B) ℓ * (D A k + D B k)
        = D (cap A B) ℓ * D A k + D (cap A B) ℓ * D B k := by ring
    _ ≤ D (cap A B) k * D A ℓ + D (cap A B) k * D B ℓ := add_le_add hA hB
    _ = D (cap A B) k * (D A ℓ + D B ℓ) := by ring

theorem upperResidual_nonneg_of_nonneg {A B : Fin r → ℕ} {k ℓ : ℤ}
    (hk : k ≤ ℓ) (hS : 0 < dropSum A B k)
    (hres : 0 ≤ upperResidual A B k) : 0 ≤ upperResidual A B ℓ := by
  have hratio := D_ratio_dropSum (A := A) (B := B)
    (cap_le_left A B) (cap_le_right A B) hk
  have hCk : D (cap A B) k ≤ dropSum A B k := by
    rw [upperResidual] at hres
    linarith
  have hSℓ : 0 ≤ dropSum A B ℓ := by
    rw [dropSum]
    have hA := D_nonneg r A ℓ
    have hB := D_nonneg r B ℓ
    linarith
  have hmul : D (cap A B) k * dropSum A B ℓ ≤ dropSum A B k * dropSum A B ℓ :=
    mul_le_mul_of_nonneg_right hCk hSℓ
  have hfinal : D (cap A B) ℓ * dropSum A B k ≤ dropSum A B ℓ * dropSum A B k := by
    calc
      D (cap A B) ℓ * dropSum A B k ≤ D (cap A B) k * dropSum A B ℓ := hratio
      _ ≤ dropSum A B k * dropSum A B ℓ := hmul
      _ = dropSum A B ℓ * dropSum A B k := by ring
  have hle : D (cap A B) ℓ ≤ dropSum A B ℓ :=
    le_of_mul_le_mul_right hfinal hS
  rw [upperResidual]
  linarith

theorem upperResidual_pos_of_pos {A B : Fin r → ℕ} {k ℓ : ℤ}
    (hk : k ≤ ℓ) (hSk : 0 < dropSum A B k) (hSℓ : 0 < dropSum A B ℓ)
    (hres : 0 < upperResidual A B k) : 0 < upperResidual A B ℓ := by
  have hratio := D_ratio_dropSum (A := A) (B := B)
    (cap_le_left A B) (cap_le_right A B) hk
  have hCk : D (cap A B) k < dropSum A B k := by
    rw [upperResidual] at hres
    linarith
  have hmul : D (cap A B) k * dropSum A B ℓ < dropSum A B k * dropSum A B ℓ :=
    mul_lt_mul_of_pos_right hCk hSℓ
  have hfinal : D (cap A B) ℓ * dropSum A B k < dropSum A B ℓ * dropSum A B k := by
    calc
      D (cap A B) ℓ * dropSum A B k ≤ D (cap A B) k * dropSum A B ℓ := hratio
      _ < dropSum A B k * dropSum A B ℓ := hmul
      _ = dropSum A B ℓ * dropSum A B k := by ring
  have hlt : D (cap A B) ℓ < dropSum A B ℓ :=
    lt_of_mul_lt_mul_right hfinal hSk.le
  rw [upperResidual]
  linarith

#print axioms KiwiLean.R229.p_step_le_of_not_lower
#print axioms KiwiLean.R229.hseq_strict_lower
#print axioms KiwiLean.R229.hseq_upper_step
#print axioms KiwiLean.R229.D_ratio_dropSum
#print axioms KiwiLean.R229.upperResidual_nonneg_of_nonneg
#print axioms KiwiLean.R229.upperResidual_pos_of_pos

end KiwiLean.R229
