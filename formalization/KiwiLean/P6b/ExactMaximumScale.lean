import KiwiLean.P6b.ExactPosetShape

/-! Uniform parameters for applying the exact nonstar comparison to all
localized contenders. -/
namespace KiwiLean.P6b.Exact

open KiwiLean.P6a Filter
noncomputable section

def sizeRecip (α : ℝ) : ℝ := 2/α
def wordTolerance (α : ℝ) (k : ℕ) : ℝ :=
  min (α/4) (1/(4*((k:ℝ)+1)*sizeRecip α))

theorem wordTolerance_pos {α : ℝ} (ha : 0 < α) (k : ℕ) :
    0 < wordTolerance α k := lt_min (by positivity) (by unfold sizeRecip; positivity)

theorem Fits.word_scales {V : Type} [Fintype V] {k K : ℕ} {p α : ℝ}
    {G : SimpleGraph V} {c : V → Fin k}
    (h : Fits p G c α K (wordTolerance α k))
    (ha : 0 < α) (hn : 0 < Fintype.card V) :
    let n := Fintype.card V
    let d := missingCount G c
    let R := sizeRecip α
    0 < R ∧ (∀ i, (n:ℝ)/R ≤ (sizes c i-2*d+1 : ℕ)) ∧
      2*(d:ℝ)*k*R/n ≤ 1/2 := by
  dsimp only
  let n := Fintype.card V
  let d := missingCount G c
  let R := sizeRecip α
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hR : 0 < R := by unfold R sizeRecip; positivity
  have hd : (d:ℝ) ≤ wordTolerance α k*n := h.loc.2.2.1
  have h₁ : (d:ℝ) ≤ α/4*n := hd.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)
  have h₂ : (d:ℝ) ≤ (1/(4*((k:ℝ)+1)*R))*n := hd.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)
  refine ⟨hR,?_,?_⟩
  · intro i
    have hh : α*(n:ℝ) ≤ sizes c i := h.loc.1 i
    have hp : 2*(d:ℝ) ≤ sizes c i := by
      have hh' : 0 ≤ α*(n:ℝ) := by positivity
      linarith only [h₁,hh,hh']
    have hpn : 2*d ≤ sizes c i := by exact_mod_cast hp
    change (n:ℝ)/R ≤ (sizes c i-2*d+1 : ℕ)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hpn,Nat.cast_mul,Nat.cast_two]
    have he : (n:ℝ)/R = α*n/2 := by unfold R sizeRecip; rw [div_div_eq_mul_div, mul_comm]
    rw [he]
    linarith only [h₁,hh]
  · change 2*(d:ℝ)*k*R/n ≤ 1/2
    have hden : 0 < 4*((k:ℝ)+1)*R := by positivity
    have hle : (d:ℝ)*(4*((k:ℝ)+1)*R) ≤ n := by
      have hh : (1/(4*((k:ℝ)+1)*R))*n = n/(4*((k:ℝ)+1)*R) := by ring
      rw [hh] at h₂
      exact (le_div_iff₀ hden).mp h₂
    have hh : 0 ≤ (d:ℝ)*R := by positivity
    exact (div_le_iff₀ hn').2 (by nlinarith only [hle,hh])

#print axioms Fits.word_scales

end
end KiwiLean.P6b.Exact
