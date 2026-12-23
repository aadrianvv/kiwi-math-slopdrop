module

public import KiwiLean.S0282.Syndrome
public import KiwiLean.S0282.Embedding

@[expose] public section

namespace KiwiLean.S0282

noncomputable section

variable {d : ℕ}

def SumBox (m : ℕ) (x : Fin d → ℤ) : Prop :=
  ∀ j, |x j| ≤ 2 * (m : ℤ)

lemma inBox_add_of_sumBox {m : ℕ} {x y : Fin d → ℤ}
    (hx : SumBox m x) (hy : SumBox m y) : InBox m (x + y) := by
  intro j
  have h := abs_add_le (x j) (y j)
  have hxj := hx j
  have hyj := hy j
  change |x j + y j| ≤ bound m at *
  unfold bound at *
  linarith

lemma inBox_two_smul_of_sumBox {m : ℕ} {x : Fin d → ℤ}
    (hx : SumBox m x) : InBox m ((2 : ℤ) • x) := by
  intro j
  calc
    |((2 : ℤ) • x) j| = 2 * |x j| := by simp [abs_mul]
    _ ≤ 2 * (2 * (m : ℤ)) := mul_le_mul_of_nonneg_left (hx j) (by norm_num)
    _ = bound m := by
      unfold bound
      ring

theorem constant_of_embedded_shell_threeAP {m q ℓ t : ℕ} {C w : ℝ}
    (hm : 0 < m) (hq : 4 * (m : ℤ) < (q : ℤ))
    (H : Fin ℓ → Fin d → ZMod q) (hker : NoShortKernel H t) (ht : t = 2 * w)
    (s : Fin ℓ → ZMod q) {x z u : Fin d → ℤ}
    (hxbox : SumBox m x) (hzbox : SumBox m z) (hubox : SumBox m u)
    (hx : Shell C w x) (hz : Shell C w z) (hu : Shell C w u)
    (_hxs : syndromeInt H x = s) (hzs : syndromeInt H z = s) (hus : syndromeInt H u = s)
    (he : embed m x + embed m z = 2 * embed m u) :
    x = u ∧ u = z := by
  have hvector : x + z = (2 : ℤ) • u :=
    threeAP_of_embed_eq hm (inBox_add_of_sumBox hxbox hzbox)
      (inBox_two_smul_of_sumBox hubox) he
  let v := u - x
  have hxv : x = u - v := by
    dsimp [v]
    abel
  have hzv : z = u + v := by
    calc
      z = (x + z) - x := by abel
      _ = (2 : ℤ) • u - x := by rw [hvector]
      _ = u + (u - x) := by rw [two_smul]; abel
      _ = u + v := rfl
  have hvbox : ∀ j, |v j| < (q : ℤ) := by
    intro j
    have hle : |v j| ≤ 4 * (m : ℤ) := by
      have h := abs_sub_le (u j) 0 (x j)
      simp only [sub_zero, zero_sub, abs_neg] at h
      have huj := hubox j
      have hxj := hxbox j
      dsimp [v]
      change |u j - x j| ≤ 4 * (m : ℤ)
      linarith
    exact hle.trans_lt hq
  have hvs : syndromeInt H u = syndromeInt H (u + v) := by
    rw [← hzv, hzs, hus]
  have hv : v = 0 := by
    apply eq_zero_of_shell_threeAP_of_noShortKernel H hker ht hvbox hvs
    · rw [← hxv]
      exact hx
    · exact hu
    · rw [← hzv]
      exact hz
  have huw : u = x := by
    calc
      u = u - 0 := (sub_zero u).symm
      _ = u - v := by rw [hv]
      _ = u - (u - x) := rfl
      _ = x := by abel
  refine ⟨huw.symm, ?_⟩
  symm
  apply add_left_cancel (a := u)
  calc
    u + z = x + z := by rw [huw]
    _ = (2 : ℤ) • u := hvector
    _ = u + u := by rw [two_smul]

end

end KiwiLean.S0282
