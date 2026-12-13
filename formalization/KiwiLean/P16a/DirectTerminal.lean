module

public import KiwiLean.P16a.Direct
public import KiwiLean.P16a.ProfileTerminal

/-! Deterministic thinning of labels made from two terminal supports. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real

/-- The products on any three symbols admit a pair within the single-terminal
budget. This condition supplies the three-position case of the exponent bound. -/
theorem direct_terminal {ι : Type} [DecidableEq ι] {θ η b e : ℝ} (hθ : θ ≤ 1/2)
    (hη : 0 < η) (hb : terminal θ + 2*η ≤ b) (hb' : b ≤ θ-η) (he : b < e) :
    ∀ᶠ n : ℕ in atTop, ∀ (E : Finset ι) (P : ι → Finset ℕ),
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
  obtain ⟨δ,hδ,hm,hδe⟩ := Profile.mesh J hη he
  filter_upwards [eventually_ge_atTop 2, Profile.profile_size ((⌈1/δ⌉₊+2)^(J+2)) hδ,
    eventually_thin_buckets (ι := ι) J hb₀ (show θ ≤ 1 by linarith) hδ hm] with n hn hsize hthin
  intro E P hE hp hprod hpair
  obtain ⟨A,x,y,p,α,β,a,hA,hcard,_,hβα,hα,ha,ht,hat,hx,hy,htail,hs⟩ :=
    exists_profile_terminal hn hb₀ hη (by linarith) hθ hδ hp hprod hpair
  have heq : terminal θ + ε = b := by unfold ε; ring
  have hc := terminal_thinning hβα (fun i _ => (ha i).2) (fun i _ => (ha i).1)
    ht (fun i _ => hat i) hα hθ hη.le hε (heq.trans_le hb')
  rw [heq] at hc
  obtain ⟨U,hu,hgain,hsmall⟩ := hthin A P x y p α β a hβα hα hc
    (hsize _ _ _ hE hcard) hx hy htail hs
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  exact ⟨U,hu.trans hA,hgain,hsmall.trans (rpow_le_rpow_of_exponent_le hn' hδe)⟩

end KiwiLean.P16a
