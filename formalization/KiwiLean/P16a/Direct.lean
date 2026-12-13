module

public import KiwiLean.P16a.Profile
public import KiwiLean.P16a.Thin

/-! From the total product bound to a small subfamily of positive support excess. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real

namespace Profile

/-- Choose the mesh after fixing the maximum tail length and both margins. -/
theorem mesh (J : ℕ) {b e η : ℝ} (hη : 0 < η) (he : b < e) :
    ∃ δ : ℝ, 0 < δ ∧ (2*(J:ℝ)+4)*δ ≤ η ∧ b+δ ≤ e := by
  have hp : 0 < 2*(J:ℝ)+4 := by positivity
  refine ⟨min (η / (2*(J:ℝ)+4)) (e-b), lt_min (div_pos hη hp) (sub_pos.mpr he),
    (le_div_iff₀' hp).mp (min_le_left _ _), ?_⟩
  linarith only [min_le_right (η / (2*(J:ℝ)+4)) (e-b)]

/-- A fixed number of profile classes costs only the mesh in the exponent. -/
theorem profile_size (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (u v : ℕ) (θ : ℝ),
      (n:ℝ)^θ ≤ u → u ≤ K*v → (n:ℝ)^(θ-δ) ≤ v := by
  have hK := (tendsto_rpow_atTop hδ).eventually_ge_atTop (K:ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hK, eventually_ge_atTop 1] with n hk hn
  intro u v θ hu hv
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine (mul_le_mul_iff_right₀ (rpow_pos_of_pos hn₀ δ)).mp ?_
  rw [← rpow_add hn₀,add_sub_cancel]
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)))
  exact_mod_cast hv

end Profile

/-- Deterministic thinning of direct labels at any exponent above D. -/
theorem direct {ι : Type} [DecidableEq ι] {θ η b e : ℝ} (hθ : θ ≤ 1) (hη : 0 < η)
    (hb : D θ < b) (hb' : b ≤ θ-η) (he : b < e) :
    ∀ᶠ n : ℕ in atTop, ∀ (E : Finset ι) (P : ι → Finset ℕ),
      (n:ℝ)^θ ≤ E.card →
      (∀ i ∈ E, ∀ z ∈ P i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-η)) →
      (∀ i ∈ E, ∏ z ∈ P i, z ≤ n) →
      ∃ A ⊆ E, (A.biUnion P).card + ⌊(n:ℝ)^b⌋₊ ≤ A.card ∧ (A.card:ℝ) ≤ (n:ℝ)^e := by
  let J := ⌈1/b⌉₊
  let ε := b - D θ
  let μ := min η ε
  have hb₀ : 0 < b := (D_nonneg θ).trans_lt hb
  have hε : 0 < ε := sub_pos.mpr hb
  have hμ : 0 < μ := lt_min hη hε
  obtain ⟨δ,hδ,hm,hδe⟩ := Profile.mesh J hμ he
  filter_upwards [eventually_ge_atTop 2, Profile.profile_size ((⌈1/δ⌉₊+2)^(J+2)) hδ,
    eventually_thin_buckets (ι := ι) J hb₀ hθ hδ hm] with n hn hsize hthin
  intro E P hE hp hprod
  obtain ⟨A,x,y,p,α,β,a,hA,hcard,_,hβα,hα,ha,ht,hx,hy,htail,hs⟩ :=
    exists_profile hn hb₀ hη (by linarith) hθ hδ hp hprod
  have heq : D θ + ε = b := by unfold ε; ring
  have hc := direct_thinning hβα (fun i _ => (ha i).2) (fun i _ => (ha i).1)
    ht hα hε.le (heq.trans_le hb')
  rw [heq] at hc
  have hα' : α ≤ θ-μ := hα.trans (sub_le_sub_left (min_le_left _ _) _)
  obtain ⟨U,hu,hgain,hsmall⟩ := hthin A P x y p α β a hβα hα' hc
    (hsize _ _ _ hE hcard) hx hy htail hs
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  exact ⟨U,hu.trans hA,hgain,hsmall.trans (rpow_le_rpow_of_exponent_le hn' hδe)⟩

end KiwiLean.P16a
