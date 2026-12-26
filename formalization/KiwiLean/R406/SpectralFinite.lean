import KiwiLean.R406.SpectralMinimal

/-! Real-axis tests for finiteness of the zero set. The growth conclusion
is proved by removing the entire multiplicity of each distinct zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace MinimalType

def Test (f : ℂ → ℂ) : Prop :=
  ((∀ z, f z = f 0) ∨ Tendsto (fun r : ℝ => ‖f (-(r:ℂ))‖) atTop atTop) ∧
  ∃ (n : ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ r : ℝ in atTop, ‖f r‖ ≤ K * r^n

lemma Test.step {f g : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (h : Test g) (g0 : g 0 ≠ 0) (mp : 0 < m)
    (e : ∀ z, f z = (z-a)^m * g z) : Test f := by
  constructor
  · right
    have low : ∀ᶠ r : ℝ in atTop, ‖g 0‖ ≤ ‖g (-(r:ℂ))‖ := by
      rcases h.1 with h|h
      · exact Eventually.of_forall (fun r => by rw [h (-(r:ℂ))])
      exact h.eventually (eventually_ge_atTop _)
    have T : Tendsto (fun r : ℝ => r - ‖a‖) atTop atTop :=
      by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (atTop : Filter ℝ) (-‖a‖) tendsto_id
    apply tendsto_atTop_mono' _ _ (T.atTop_mul_const (norm_pos_iff.mpr g0))
    filter_upwards [low,T.eventually (eventually_ge_atTop 1),eventually_ge_atTop 0]
      with r hr rp rn
    have K := norm_sub_norm_le (-(r:ℂ)) a
    rw [norm_neg,Complex.norm_real,norm_eq_abs,abs_of_nonneg rn] at K
    rw [e,norm_mul,norm_pow]
    exact mul_le_mul (K.trans (le_self_pow₀ (rp.trans K) mp.ne')) hr (norm_nonneg _)
      (by positivity)
  obtain ⟨n,K,kp,H⟩ := h.2
  refine ⟨m+n,2^m*K,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop ‖a‖] with r hr ra
  have rp := (norm_nonneg a).trans ra
  have B : ‖(r:ℂ)-a‖ ≤ 2*r := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,norm_eq_abs,abs_of_nonneg rp]
    linarith
  rw [e,norm_mul,norm_pow,pow_add]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) B m) hr (norm_nonneg _) (by positivity)).trans_eq
  rw [mul_pow]
  ring

lemma test {F : Set ℂ} (finite : F.Finite) {f : ℂ → ℂ} (m : MinimalType f)
    (d : Differentiable ℂ f) (n : f 0 ≠ 0) (sub : ∀ z, f z = 0 → z ∈ F) : Test f := by
  induction F, finite using Set.Finite.induction_on generalizing f with
  | empty =>
    have H := m.constant d (fun z hz => sub z hz)
    exact ⟨Or.inl H,0,‖f 0‖,norm_pos_iff.mpr n,
      Eventually.of_forall (fun r => by rw [H r,pow_zero,mul_one])⟩
  | @insert a F fresh _ ih =>
    by_cases h : f a = 0
    · obtain ⟨p,G,D,ne,E⟩ := Fold.remove_origin (f := fun z => f (z+a))
        (d.comp (differentiable_id.add_const _)) ⟨-a,by simpa using n⟩
      let g := fun z => G (z-a)
      have dg : Differentiable ℂ g := D.comp (differentiable_id.sub_const _)
      have eq (z : ℂ) : f z = (z-a)^p * g z := by simpa [g] using E (z-a)
      have pp : 0 < p := by
        by_contra! h'
        have e := E 0
        simp [Nat.eq_zero_of_le_zero h',h] at e
        exact ne e.symm
      have g0 : g 0 ≠ 0 := by intro q; apply n; rw [eq,q,mul_zero]
      have S (z : ℂ) (hz : g z = 0) : z ∈ F := by
        rcases sub z (by rw [eq,hz,mul_zero]) with e|e
        · subst z
          exact (ne (by simpa [g] using hz)).elim
        exact e
      exact (ih (m.remove dg g0 eq) dg g0 S).step g0 pp eq
    exact ih m d n (fun z hz => (mem_insert_iff.mp (sub z hz)).resolve_left
      (fun e => h (e ▸ hz)))

end MinimalType
end KiwiLean.R406
