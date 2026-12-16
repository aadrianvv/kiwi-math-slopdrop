import KiwiLean.R403Windows

/-! # The periodic kernel of a forward difference

Two bounded sets with the same projection modulo integral translates
of v give equivalent L² spaces of periodic functions. In particular
if one is a fundamental strip, its lattice basis transports to the
entire periodic subspace of the other. We need no disintegration
or regularity of endpoints of fibres.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal lp Classical Topology Pointwise

noncomputable section
namespace KiwiLean.R403.Riesz

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddRightInvariant] {v : E} {A B : Set E}

/-- Periodicity only where the two translated points belong to the domain. -/
def PeriodicOn (μ : Measure E) (A : Set E) (v : E) (f : E → ℂ) : Prop :=
  ∀ n : ℤ, ∀ᵐ x ∂μ.restrict A, x + n • v ∈ A → f (x + n • v) = f x

/-- Each target point copies some source representative. -/
def Copies (μ : Measure E) (A B : Set E) (v : E) (f g : E → ℂ) : Prop :=
  ∀ᵐ x ∂μ.restrict B, ∃ n : ℤ, x + n • v ∈ A ∧ g x = f (x + n • v)

private theorem shifted_all {f : E → ℂ} (hA : MeasurableSet A) (hf : PeriodicOn μ A v f)
    (B : Set E) :
    ∀ᵐ x ∂μ.restrict B, ∀ m n : ℤ, x+m • v ∈ A → x+n • v ∈ A →
      f (x+n • v) = f (x+m • v) := by
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => ?_
  filter_upwards [ae_add_mem hA (hf (n-m)) (m • v) B] with x hx
  simpa only [sub_smul, show x + m • v + (n • v - m • v) = x + n • v by abel] using hx

theorem Copies.periodic {f g : E → ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : Copies μ A B v f g) (hf : PeriodicOn μ A v f) : PeriodicOn μ B v g := by
  intro n
  filter_upwards [h, shifted_all hA hf B, ae_add_mem hB h (n • v) B] with x hx he hx'
  intro hn
  obtain ⟨j, hj, hj'⟩ := hx
  obtain ⟨k, hk, hk'⟩ := hx' hn
  rw [add_assoc, ← add_smul] at hk hk'
  exact hk'.trans ((he j (n+k) hj hk).trans hj'.symm)

theorem Copies.return_eq {f g r : E → ℂ} (hB : MeasurableSet B)
    (h : Copies μ A B v f g) (h' : Copies μ B A v g r) (hf : PeriodicOn μ A v f) :
    r =ᵐ[μ.restrict A] f := by
  have hm : ∀ᵐ x ∂μ.restrict A, ∀ m : ℤ, x + m • v ∈ B →
      ∃ n : ℤ, x + m • v + n • v ∈ A ∧ g (x + m • v) = f (x + m • v + n • v) :=
    ae_all_iff.mpr fun m => ae_add_mem hB h (m • v) A
  filter_upwards [h', hm, ae_all_iff.mpr hf] with x hx hx' he
  obtain ⟨j, hj, hj'⟩ := hx
  obtain ⟨k, hk, hk'⟩ := hx' j hj
  rw [add_assoc, ← add_smul] at hk hk'
  exact hj'.trans (hk'.trans (he (j+k) hk))

variable [InnerProductSpace ℝ E]

omit [μ.IsAddRightInvariant] in
/-- The compact sets in the lifting step require only finitely many
integral translates. -/
theorem finite_period_cover {C D : Set E} (hC : IsCompact C) (hD : IsCompact D)
    (ha : A ⊆ C) (hb : B ⊆ D) (hv : v ≠ 0)
    (h : ∀ᵐ x ∂μ.restrict B, ∃ n : ℤ, x+n • v ∈ A) :
    ∃ F : Finset ℤ, ∀ᵐ x ∂μ.restrict B, ∃ n ∈ F, x+n • v ∈ A := by
  obtain ⟨c, hc⟩ := hC.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨d, hd⟩ := hD.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨N, hN⟩ := exists_nat_gt ((c+d)/‖v‖)
  refine ⟨Finset.Icc (-(N:ℤ)) N, ?_⟩
  have hB := ae_mono (Measure.restrict_mono_set μ hb) (ae_restrict_mem hD.measurableSet)
  filter_upwards [hB, h] with x hx he
  obtain ⟨n, hn⟩ := he
  refine ⟨n, Finset.mem_Icc.mpr ?_, hn⟩
  have hn' : ‖n • v‖ ≤ c + d := by
    simpa only [add_sub_cancel_left] using (norm_sub_le (x+n • v) x).trans
      (add_le_add (hc _ (ha hn)) (hd _ hx))
  rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs] at hn'
  have hl := (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hn'
  have hn'' : |(n : ℝ)| ≤ N := hl.trans hN.le
  exact_mod_cast abs_le.mp hn''

/-- Bounded copying from A to B. -/
theorem copy_periodic {C D : Set E} (hC : IsCompact C) (hD : IsCompact D)
    (ha : A ⊆ C) (hb : B ⊆ D) (hv : v ≠ 0) (hA : MeasurableSet A)
    (h : ∀ᵐ x ∂μ.restrict B, ∃ n : ℤ, x+n • v ∈ A) :
    ∃ T : Lp ℂ 2 (μ.restrict A) →L[ℂ] Lp ℂ 2 (μ.restrict B),
      ∀ f : Lp ℂ 2 (μ.restrict A), Copies μ A B v f (T f) := by
  obtain ⟨F, hF⟩ := finite_period_cover hC hD ha hb hv h
  obtain ⟨T, ht⟩ := finite_copies μ hA (fun n : ℤ => n • v)
    (fun _ => ContinuousLinearMap.id ℂ _) F hF
  refine ⟨T, fun f => ?_⟩
  filter_upwards [ht f] with x hx
  obtain ⟨n, _, hn, he⟩ := hx
  exact ⟨n, hn, he⟩

variable {ι : Type*}

omit [MeasurableSpace E] [BorelSpace E] in
theorem wave_zsmul (t v : E) (n : ℤ) : rieszWave t (n • v) = rieszWave t v ^ n := by
  unfold rieszWave
  rw [← Complex.exp_int_mul, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right]
  simp [mul_assoc]

theorem Copies.wave {f g : E → ℂ} (hA : MeasurableSet A) (h : Copies μ A B v f g)
    {t : E} (hf : f =ᵐ[μ.restrict A] rieszWave t) (ht : rieszWave t v = 1) :
    g =ᵐ[μ.restrict B] rieszWave t := by
  have hm : ∀ᵐ x ∂μ.restrict B, ∀ n : ℤ, x+n • v ∈ A →
      f (x+n • v) = rieszWave t (x+n • v) :=
    ae_all_iff.mpr fun n => ae_add_mem hA hf (n • v) B
  filter_upwards [h, hm] with x hx he
  obtain ⟨n, hn, he'⟩ := hx
  rw [he', he n hn, wave_add_right, wave_zsmul, ht, one_zpow, mul_one]

/-- Transfer a lattice basis from a bounded half-open fundamental cell
to the periodic subspace of a bounded set whose translates cover it. -/
theorem periodic_basis {C D : Set E} (hC : IsCompact C) (hD : IsCompact D)
    (ha : A ⊆ C) (hb : B ⊆ D) (hv : v ≠ 0) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h₁ : ∀ᵐ x ∂μ.restrict B, ∃ n : ℤ, x+n • v ∈ A)
    (h₂ : ∀ᵐ x ∂μ.restrict A, ∃ n : ℤ, x+n • v ∈ B)
    (h₃ : ∀ x ∈ A, ∀ n : ℤ, x+n • v ∈ A → n = 0)
    {t : ι → E} {S : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 (μ.restrict A)}
    (hS : Synthesizes S.toContinuousLinearMap t) (ht : ∀ i, rieszWave (t i) v = 1) :
    ∃ U : ℓ²(ι, ℂ) →L[ℂ] Lp ℂ 2 (μ.restrict B), Synthesizes U t ∧
      Function.Injective U ∧ ∀ g : Lp ℂ 2 (μ.restrict B),
        PeriodicOn μ B v g ↔ ∃ b, U b = g := by
  obtain ⟨P, hp⟩ := copy_periodic hC hD ha hb hv hA h₁
  obtain ⟨Q, hq⟩ := copy_periodic hD hC hb ha hv hB h₂
  have hall (f : E → ℂ) : PeriodicOn μ A v f := by
    intro n
    filter_upwards [ae_restrict_mem hA] with x hx
    intro hn
    rw [h₃ _ hx _ hn, zero_smul, add_zero]
  have hleft : Function.LeftInverse Q P := by
    intro f
    exact Lp.ext ((hp f).return_eq hB (hq (P f)) (hall f))
  refine ⟨P.comp S.toContinuousLinearMap, fun i => ?_, hleft.injective.comp S.injective,
    fun g => ⟨?_, ?_⟩⟩
  · exact (hp (S (impulse i))).wave hA (hS i) (ht i)
  · intro hg
    refine ⟨S.symm (Q g), ?_⟩
    change P (S (S.symm (Q g))) = g
    rw [S.apply_symm_apply]
    exact Lp.ext ((hq g).return_eq hA (hp (Q g)) hg)
  · rintro ⟨b, rfl⟩
    exact (hp (S b)).periodic hA hB (hall _)

end KiwiLean.R403.Riesz

