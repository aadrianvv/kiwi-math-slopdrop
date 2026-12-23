import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Multiplicative control of the same family of curves is sufficient for
continuity of their unrestricted infimum. This avoids assuming minimizing
curves or a uniform finite cutoff when proving the equality companion. -/
namespace KiwiLean.S0002.GirthContinuity
open Set Filter
open scoped Topology
noncomputable section

variable {α : Type*} [Nonempty α]
def value (f : α → ℝ) : ℝ := sInf (range f)

omit [Nonempty α] in
lemma range_bdd (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : BddBelow (range f) :=
  ⟨0, by rintro x ⟨a,rfl⟩; exact hf a⟩

lemma val_nonneg (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ value f := by
  apply le_csInf (range_nonempty f)
  rintro x ⟨a,rfl⟩
  exact hf a

omit [Nonempty α] in
lemma val_le (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (a : α) : value f ≤ f a :=
  csInf_le (range_bdd f hf) (mem_range_self a)

lemma val_lower (f g : α → ℝ) (hf : ∀ a, 0 ≤ f a) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, c*f a ≤ g a) : c*value f ≤ value g := by
  apply le_csInf (range_nonempty g)
  rintro x ⟨a,rfl⟩
  exact (mul_le_mul_of_nonneg_left (val_le f hf a) hc).trans (h a)

lemma val_upper (f g : α → ℝ) (hg : ∀ a, 0 ≤ g a) {c : ℝ} (hc : 0 < c)
    (h : ∀ a, g a ≤ c*f a) : value g ≤ c*value f := by
  have h' : ∀ a, c⁻¹*g a ≤ f a := by
    intro a
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hc).2 (by simpa [mul_comm] using h a)
  have hv := val_lower g f hg (inv_nonneg.mpr hc.le) h'
  rw [← div_eq_inv_mul] at hv
  exact (div_le_iff₀ hc).1 hv |>.trans_eq (mul_comm _ _)

/-- Uniform two-sided multiplicative comparison suffices for continuity
at a parameter, even when none of the infima is attained. -/
theorem continuousAt_value {β : Type*} [TopologicalSpace β] (L : β → α → ℝ) (t : β)
    (hL : ∀ s a, 0 ≤ L s a)
    (hrel : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t,
        ∀ a, (1-ε)*L t a ≤ L s a ∧ L s a ≤ (1+ε)*L t a) :
    ContinuousAt (fun s => value (L s)) t := by
  rw [Metric.continuousAt_iff']
  intro δ hδ
  let ε := min (1/2 : ℝ) (δ/(value (L t)+1))
  have ht := val_nonneg (L t) (hL t)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1/2 := min_le_left _ _
  have hε2 : ε ≤ δ/(value (L t)+1) := min_le_right _ _
  have hbound : ε*value (L t)<δ := by
    have H := (le_div_iff₀ (by linarith : 0 < value (L t)+1)).1 hε2
    linarith
  filter_upwards [hrel ε hε] with s hs
  have lo := val_lower (L t) (L s) (hL t) (show 0≤1-ε by linarith) (fun a => (hs a).1)
  have hi := val_upper (L t) (L s) (hL s) (show 0<1+ε by linarith) (fun a => (hs a).2)
  rw [Real.dist_eq,abs_lt]
  constructor <;> nlinarith [lo,hi,hbound]

end
end KiwiLean.S0002.GirthContinuity
