module

public import KiwiLean.P16a.Window

/-! Uniform thinning near and below the square-root threshold. Here the
number of positions in a profile is bounded independently of n. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real

theorem Window.direct {n : ℕ} {δ : ℝ} (H : Window n δ) {ι : Type} [DecidableEq ι] {θ η b e : ℝ} (hθ : θ ≤ 1) (hη : 0 < η)
    (hb : D θ < b) (hb' : b ≤ θ-η) (he : b+δ ≤ e)
    (hmin : 1/8 ≤ b) (hgap : 36*δ ≤ η) (hgap' : 36*δ ≤ b-D θ) :
    ∀ (E : Finset ι) (P : ι → Finset ℕ),
      (n:ℝ)^θ ≤ E.card →
      (∀ i ∈ E, ∀ z ∈ P i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-η)) →
      (∀ i ∈ E, ∏ z ∈ P i, z ≤ n) →
      ∃ A ⊆ E, (A.biUnion P).card + ⌊(n:ℝ)^b⌋₊ ≤ A.card ∧ (A.card:ℝ) ≤ (n:ℝ)^e := by
  let J := ⌈1/b⌉₊
  let ε := b - D θ
  let μ := min η ε
  have hb₀ : 0 < b := (D_nonneg θ).trans_lt hb
  have hε : 0 < ε := sub_pos.mpr hb
  have hJ : J ≤ 16 := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hb₀]; push_cast; linarith
  have hn := H.base
  have hδ := H.pos
  have hm : (2*(J:ℝ)+4)*δ ≤ μ := by
    have hu : (J:ℝ) ≤ 16 := by exact_mod_cast hJ
    have hv := mul_le_mul_of_nonneg_right hu hδ.le
    exact le_min (by linarith only [hv,hgap]) (by unfold ε; linarith only [hv,hgap'])
  have hthin := thin_buckets_of_large (ι := ι) J hb₀ (show θ ≤ 1 by linarith) hδ hm (H.big hJ)
  intro E P hE hp hprod
  obtain ⟨A,x,y,p,α,β,a,hA,hcard,_,hβα,hα,ha,ht,hx,hy,htail,hs⟩ :=
    exists_profile hn hb₀ hη (by linarith) hθ hδ hp hprod
  have heq : D θ + ε = b := by unfold ε; ring
  have hc := direct_thinning hβα (fun i _ => (ha i).2) (fun i _ => (ha i).1)
    ht hα hε.le (heq.trans_le hb')
  rw [heq] at hc
  have hα' : α ≤ θ-μ := hα.trans (sub_le_sub_left (min_le_left _ _) _)
  obtain ⟨U,hu,hgain,hsmall⟩ := hthin A P x y p α β a hβα hα' hc
    (H.profile_size hJ _ _ _ hE hcard) hx hy htail hs
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  exact ⟨U,hu.trans hA,hgain,hsmall.trans (rpow_le_rpow_of_exponent_le hn' he)⟩

theorem Window.direct_terminal {n : ℕ} {δ : ℝ} (H : Window n δ) {ι : Type} [DecidableEq ι] {θ η b e : ℝ} (hθ : θ ≤ 1/2)
    (hη : 0 < η) (hb : terminal θ + 2*η ≤ b) (hb' : b ≤ θ-η) (he : b+δ ≤ e)
    (hmin : 1/8 ≤ b) (hgap : 36*δ ≤ η) :
    ∀ (E : Finset ι) (P : ι → Finset ℕ),
      (n:ℝ)^θ ≤ E.card →
      (∀ i ∈ E, ∀ z ∈ P i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-η)) →
      (∀ i ∈ E, ((∏ z ∈ P i, z : ℕ) : ℝ) ≤ ((n:ℝ)^(1-θ+η))^2) →
      (∀ i ∈ E, ∀ z ∈ P i, ∀ w ∈ P i, ∀ p ∈ P i, z ≠ w → z ≠ p → w ≠ p →
        (z:ℝ)*w ≤ (n:ℝ)^(1-θ+η) ∨ (z:ℝ)*p ≤ (n:ℝ)^(1-θ+η) ∨
          (w:ℝ)*p ≤ (n:ℝ)^(1-θ+η)) →
      ∃ A ⊆ E, (A.biUnion P).card + ⌊(n:ℝ)^b⌋₊ ≤ A.card ∧ (A.card:ℝ) ≤ (n:ℝ)^e := by
  let J := ⌈2/b⌉₊
  let ε := b - terminal θ
  have hb₀ : 0 < b := by unfold terminal at hb; linarith
  have hε : 2*η ≤ ε := by unfold ε; linarith
  have hJ : J ≤ 16 := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hb₀]; push_cast; linarith
  have hn := H.base
  have hδ := H.pos
  have hm : (2*(J:ℝ)+4)*δ ≤ η := by
    have hu : (J:ℝ) ≤ 16 := by exact_mod_cast hJ
    have hv := mul_le_mul_of_nonneg_right hu hδ.le
    linarith only [hv,hgap]
  have hthin := thin_buckets_of_large (ι := ι) J hb₀ (show θ ≤ 1 by linarith) hδ hm (H.big hJ)
  intro E P hE hp hprod hpair
  obtain ⟨A,x,y,p,α,β,a,hA,hcard,_,hβα,hα,ha,ht,hat,hx,hy,htail,hs⟩ :=
    exists_profile_terminal hn hb₀ hη (by linarith) hθ hδ hp hprod hpair
  have heq : terminal θ + ε = b := by unfold ε; ring
  have hc := terminal_thinning hβα (fun i _ => (ha i).2) (fun i _ => (ha i).1)
    ht (fun i _ => hat i) hα hθ hη.le hε (heq.trans_le hb')
  rw [heq] at hc
  obtain ⟨U,hu,hgain,hsmall⟩ := hthin A P x y p α β a hβα hα hc
    (H.profile_size hJ _ _ _ hE hcard) hx hy htail hs
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  exact ⟨U,hu.trans hA,hgain,hsmall.trans (rpow_le_rpow_of_exponent_le hn' he)⟩

end KiwiLean.P16a
