import KiwiLean.R200.FieldMean

namespace KiwiLean.R200

open KiwiLean.R209

abbrev Draw (p : ℕ) := ZMod p × (ZMod p ≃ Fin p) × (ZMod p ≃ Fin p)

def drawKey {p : ℕ} [Fact p.Prime] (d : Draw p) :=
  orderKey d.1 d.2.1 d.2.2

theorem drawKey_injective {p : ℕ} [Fact p.Prime] (d : Draw p) :
    Function.Injective (drawKey d) :=
  orderKey_injective d.1 d.2.1 d.2.2

noncomputable def drawLCS {p : ℕ} [Fact p.Prime] (d e : Draw p) : ℕ :=
  commonOrderLength (drawKey d) (drawKey e)

noncomputable def sameIndexBound {p : ℕ} [Fact p.Prime] (d : Draw p)
    (e : (ZMod p ≃ Fin p) × (ZMod p ≃ Fin p)) : ℝ :=
  (p : ℝ) * (commonOrderLength d.2.1 e.1 : ℝ) * (commonOrderLength d.2.2 e.2 : ℝ)

theorem drawLCS_le_ite {p : ℕ} [Fact p.Prime] (d e : Draw p) :
    (drawLCS d e : ℝ) ≤ if e.1 = d.1 then sameIndexBound d e.2 else 4 * (p : ℝ) := by
  rcases d with ⟨i, od, id⟩
  rcases e with ⟨j, oe, ie⟩
  by_cases h : j = i
  · subst j
    simp only [ite_true]
    apply le_of_eq
    simp only [drawLCS, drawKey, sameIndexBound]
    rw [commonOrderLength_same_index]
    push_cast
    ring
  · simp only [h, ite_false]
    have hb := (commonOrderLength_distinct_index (i := i) (j := j) (Ne.symm h)
      od id oe ie).2
    simp only [drawLCS, drawKey]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_lt hb)

theorem uniformSameIndexBound_le {p : ℕ} [Fact p.Prime] (d : Draw p) :
    uniformAvg (sameIndexBound d) ≤ 64 * (p : ℝ) ^ 2 := by
  let f : (ZMod p ≃ Fin p) → ℝ := fun o => (commonOrderLength d.2.1 o : ℝ)
  let g : (ZMod p ≃ Fin p) → ℝ := fun o => (commonOrderLength d.2.2 o : ℝ)
  have hf : uniformAvg f ≤ 8 * Real.sqrt (p : ℝ) := uniformFieldOrderMean_le _
  have hg : uniformAvg g ≤ 8 * Real.sqrt (p : ℝ) := uniformFieldOrderMean_le _
  have hg0 : 0 ≤ uniformAvg g := uniformAvg_nonneg fun _ => by positivity
  have hsqrt : (8 * Real.sqrt (p : ℝ)) * (8 * Real.sqrt (p : ℝ)) = 64 * (p : ℝ) := by
    calc
      (8 * Real.sqrt (p : ℝ)) * (8 * Real.sqrt (p : ℝ)) =
          64 * (Real.sqrt (p : ℝ)) ^ 2 := by ring
      _ = 64 * (p : ℝ) := by rw [Real.sq_sqrt (by positivity)]
  calc
    uniformAvg (sameIndexBound d) = (p : ℝ) * (uniformAvg f * uniformAvg g) := by
      rw [show sameIndexBound d = fun e => (p : ℝ) * (f e.1 * g e.2) by
        funext e
        simp only [sameIndexBound, f, g]
        ring]
      rw [uniformAvg_const_mul, uniformAvg_product]
    _ ≤ (p : ℝ) * ((8 * Real.sqrt (p : ℝ)) * (8 * Real.sqrt (p : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hf hg hg0 (by positivity)
    _ = 64 * (p : ℝ) ^ 2 := by rw [hsqrt]; ring

theorem uniformDrawLCS_le {p : ℕ} [Fact p.Prime] (d : Draw p) :
    uniformAvg (fun e => (drawLCS d e : ℝ)) ≤ 68 * (p : ℝ) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ p by omega)
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hw0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hw1 : 0 ≤ 1 - 1 / (p : ℝ) := by
    have h : 1 / (p : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hpR
    linarith
  calc
    uniformAvg (fun e => (drawLCS d e : ℝ)) ≤
        uniformAvg (fun e : Draw p => if e.1 = d.1 then sameIndexBound d e.2 else 4 * (p : ℝ)) :=
      uniformAvg_mono (drawLCS_le_ite d)
    _ = (1 / (Fintype.card (ZMod p) : ℝ)) * uniformAvg (sameIndexBound d) +
        (1 - 1 / (Fintype.card (ZMod p) : ℝ)) * (4 * (p : ℝ)) := by
      rw [uniformAvg_ite_fst]
    _ = (1 / (p : ℝ)) * uniformAvg (sameIndexBound d) +
        (1 - 1 / (p : ℝ)) * (4 * (p : ℝ)) := by rw [ZMod.card]
    _ ≤ (1 / (p : ℝ)) * (64 * (p : ℝ) ^ 2) +
        (1 - 1 / (p : ℝ)) * (4 * (p : ℝ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (uniformSameIndexBound_le d) hw0)
        (mul_le_mul_of_nonneg_left le_rfl hw1)
    _ = 68 * (p : ℝ) - 4 := by field_simp; ring
    _ ≤ 68 * (p : ℝ) := by linarith

theorem uniformDrawPairLCS_le {p : ℕ} [Fact p.Prime] :
    uniformAvg (fun x : Draw p × Draw p => (drawLCS x.1 x.2 : ℝ)) ≤ 68 * (p : ℝ) := by
  change uniformAvg (fun x : Draw p × Draw p =>
    (fun d e : Draw p => (drawLCS d e : ℝ)) x.1 x.2) ≤ 68 * (p : ℝ)
  rw [uniformAvg_product_left (fun d e : Draw p => (drawLCS d e : ℝ))]
  calc
    uniformAvg (fun d => uniformAvg (fun e => (drawLCS d e : ℝ))) ≤
        uniformAvg (fun _ : Draw p => 68 * (p : ℝ)) :=
      uniformAvg_mono fun d => uniformDrawLCS_le d
    _ = 68 * (p : ℝ) := uniformAvg_const _

theorem uniformRestrictedDrawLCS_le {p n : ℕ} [Fact p.Prime]
    (e : Fin n ↪ Letter (ZMod p)) :
    uniformAvg (fun x : Draw p × Draw p =>
      (commonOrderLength (drawKey x.1 ∘ e) (drawKey x.2 ∘ e) : ℝ)) ≤ 68 * (p : ℝ) := by
  calc
    uniformAvg (fun x : Draw p × Draw p =>
        (commonOrderLength (drawKey x.1 ∘ e) (drawKey x.2 ∘ e) : ℝ)) ≤
      uniformAvg (fun x : Draw p × Draw p => (drawLCS x.1 x.2 : ℝ)) := by
      apply uniformAvg_mono
      intro x
      exact (Nat.cast_le (α := ℝ)).mpr
        (commonOrderLength_comp_embedding_le e (drawKey x.1) (drawKey x.2))
    _ ≤ 68 * (p : ℝ) := uniformDrawPairLCS_le

end KiwiLean.R200
