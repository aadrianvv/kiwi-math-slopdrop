module

public import KiwiLean.P6a.Scalar
public import KiwiLean.P6a.EntropyShape

/-! The minimum Shannon entropy of a finite law at fixed collision probability. -/
@[expose] public section
namespace KiwiLean.P6a.Scalar
open Real Finset

variable {ι : Type*} {h : ℝ → ℝ}

/-- For k entries a and one entry b, the parameter in (1) is b/a. -/
private lemma eval_profile (p : Profile h) {k : ℕ} {a b : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (hm : k*a+b = 1) :
    h (k*a^2+b^2) = -(k*(a * log a) + b * log b) := by
  let t := b/a
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hb ha.le, (div_le_one ha).mpr hba⟩
  have hta : t*a = b := div_mul_cancel₀ _ ha.ne'
  have he : (k : ℝ)+t = a⁻¹ := by
    apply mul_right_cancel₀ ha.ne'
    rw [add_mul, hta, hm, inv_mul_cancel₀ ha.ne']
  have hx : X k t = k*a^2+b^2 := by
    rw [X, he, inv_pow, div_inv_eq_mul, ← hta]
    ring
  have hl : b * log b = b * (log t + log a) := by
    rcases eq_or_lt_of_le hb with rfl | hb
    · simp
    rw [← log_mul (show t ≠ 0 from (div_pos hb ha).ne') ha.ne', hta]
  rw [← hx, p k hk t ht, H, he, log_inv, div_inv_eq_mul, hl]
  linarith only [congrArg (fun x => x * log a) hm, congrArg (fun x => x * log t) hta]

/-- Every finite probability law has entropy at least the value of the
profile at its collision probability, including laws with vanishing atoms. -/
theorem Profile.entropy [Fintype ι] (p : Profile h) (z : ι → ℝ)
    (hn : ∀ i, 0 ≤ z i) (hs : ∑ i, z i = 1) :
    h (∑ i, z i^2) ≤ -(∑ i, z i * log (z i)) := by
  obtain ⟨k, a, b, hk, ha, hb, hba, hm, hq, hl⟩ := Entropy.shape hn hs
  rw [← hq, eval_profile p hk ha hb hba hm]
  exact neg_le_neg hl

/-- Finset form for a probability law supported on a clique. -/
theorem Profile.entropy_finset (p : Profile h) (s : Finset ι) (z : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ z i) (hs : ∑ i ∈ s, z i = 1) :
    h (∑ i ∈ s, z i^2) ≤ -(∑ i ∈ s, z i * log (z i)) := by
  classical
  have eq (f : ι → ℝ) : ∑ i ∈ s, f i = ∑ i : s, f i := sum_subtype s (fun _ => Iff.rfl) _
  rw [eq] at hs
  rw [eq, eq (fun i => z i * log (z i))]
  exact p.entropy (fun i : s => z i) (fun i => hn i i.property) hs

/-- For every positive collision probability there is a finite probability
vector realizing the profile, so the universal lower estimate is sharp. -/
theorem Profile.attained (p : Profile h) {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    ∃ (n : ℕ) (z : Fin n → ℝ), (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = 1 ∧
      (∑ i, z i ^ 2) = x ∧ -(∑ i, z i * log (z i)) = h x := by
  obtain ⟨k, hk, hbranch⟩ := branch hx
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨t, ht, rfl⟩ := param hk' hbranch
  let a := ((k : ℝ)+t)⁻¹
  let b := t*a
  let z : Fin (k+1) → ℝ := Fin.cases b (fun _ => a)
  have hpos := add_pos_of_pos_of_nonneg hk' ht.1
  have ha : 0 < a := inv_pos.mpr hpos
  have hb : 0 ≤ b := mul_nonneg ht.1 ha.le
  have hba : b ≤ a := mul_le_of_le_one_left ha.le ht.2
  have hm : k*a + b = 1 := by rw [show b = t*a from rfl, ← add_mul, mul_inv_cancel₀ hpos.ne']
  have hq : k*a^2 + b^2 = X k t := by
    unfold X a b
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  have eq (f : ℝ → ℝ) : ∑ i, f (z i) = k*f a + f b := by
    rw [Fin.sum_univ_succ]
    simp [z, add_comm]
  refine ⟨k+1, z, ?_, (eq id).trans hm, (eq (· ^ 2)).trans hq, ?_⟩
  · intro i
    refine Fin.cases hb (fun _ => ha.le) i
  rw [eq (fun x => x * log x), ← hq, eval_profile p hk ha hb hba hm]

end KiwiLean.P6a.Scalar
