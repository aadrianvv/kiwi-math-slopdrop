import KiwiLean.R403Windows

/-! # Extending exponentials and forming a lifted basis

Finite translates of the smaller set allow one to transport synthesis
to any compact target, after correcting phases. The forward difference
of the transported synthesis is invertible when the old frequencies
avoid resonance. Its missing subspace is exactly the kernel of the
forward difference.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal lp Classical Topology Pointwise

noncomputable section
namespace KiwiLean.R403.Riesz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
    {A Ω : Set E} {ι κ : Type*}

omit [BorelSpace E] [μ.IsAddRightInvariant] in
/-- Translate the synthesis operator with the compensating phases. -/
private theorem translated_synthesis {t : ι → E} {S : ℓ²(ι, ℂ) →L[ℂ] Lp ℂ 2 μ}
    (hS : Synthesizes S t) (u : E) :
    ∃ T : ℓ²(ι, ℂ) →L[ℂ] Lp ℂ 2 μ,
      ∀ i, ∀ᵐ x ∂μ, T (impulse i) x = rieszWave (t i) (x-u) := by
  let a := fun i => rieszWave (t i) (-u)
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => (wave_norm _ _).le
  refine ⟨S.comp (diag zero_le_one ha), fun i => ?_⟩
  rw [ContinuousLinearMap.comp_apply, diag_impulse, map_smul]
  filter_upwards [Lp.coeFn_smul (a i) (S (impulse i)), hS i] with x hx h
  rw [hx, Pi.smul_apply, smul_eq_mul, h, sub_eq_add_neg, wave_add_right, mul_comm]

theorem extend_synthesis (hA : MeasurableSet A) (hi : (interior A).Nonempty)
    (hΩ : IsCompact Ω) {t : ι → E} {S : ℓ²(ι, ℂ) →L[ℂ] Lp ℂ 2 (μ.restrict A)}
    (hS : Synthesizes S t) :
    ∃ T : ℓ²(ι, ℂ) →L[ℂ] Lp ℂ 2 (μ.restrict Ω), Synthesizes T t := by
  let U : E → Set E := fun u => {x | x + u ∈ interior A}
  obtain ⟨p, hp⟩ := hi
  have hc : Ω ⊆ ⋃ u, U u := fun x _ => mem_iUnion.mpr
    ⟨p-x, show x+(p-x) ∈ interior A by simpa using hp⟩
  obtain ⟨F, hF⟩ := hΩ.elim_finite_subcover U
    (fun _ => isOpen_interior.preimage (continuous_id.add continuous_const)) hc
  have hcov : ∀ᵐ x ∂μ.restrict Ω, ∃ u ∈ F, x+u ∈ A := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hF hx)
    exact ⟨u, hu, interior_subset hxu⟩
  choose T hT using translated_synthesis hS
  obtain ⟨R, hR⟩ := finite_copies μ hA id T F hcov
  refine ⟨R, fun i => ?_⟩
  have he : ∀ᵐ x ∂μ.restrict Ω, ∀ u ∈ F, x+u ∈ A →
      T u (impulse i) (x+u) = rieszWave (t i) ((x+u)-u) :=
    F.eventually_all.mpr fun u _ => ae_add_mem hA (hT u i) u Ω
  filter_upwards [hR (impulse i), he] with x hx he'
  obtain ⟨u, hu, hm, hv⟩ := hx
  exact hv.trans ((he' u hu hm).trans (by rw [add_sub_cancel_right]))

omit [InnerProductSpace ℝ E] in
/-- Forward difference along the generator, as an actual bounded
operator on the two restricted L² spaces. -/
theorem exists_difference (μ : Measure E) [μ.IsAddRightInvariant] {v : E}
    (hA : MeasurableSet A) (hΩ : MeasurableSet Ω)
    (hsub : A ⊆ Ω) (hshift : ∀ x ∈ A, x+v ∈ Ω) :
    ∃ D : Lp ℂ 2 (μ.restrict Ω) →L[ℂ] Lp ℂ 2 (μ.restrict A),
      ∀ f, ∀ᵐ x ∂μ.restrict A, D f x = f (x+v) - f x := by
  obtain ⟨P, hp⟩ := copy_piece μ A v hΩ hA hshift
  obtain ⟨Q, hq⟩ := copy_piece μ A 0 hΩ hA (fun x hx => by simpa using hsub hx)
  refine ⟨P-Q, fun f => ?_⟩
  filter_upwards [ae_restrict_mem hA, hp f, hq f, Lp.coeFn_sub (P f) (Q f)] with x hx h₁ h₂ h₃
  rw [sub_apply, h₃, Pi.sub_apply, h₁, h₂, indicator_of_mem hx, indicator_of_mem hx, add_zero]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {J : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]

/-- Equality of bounded maps from sequence space tested on point masses. -/
theorem impulse_ext {P Q : ℓ²(ι, ℂ) →L[ℂ] H} (he : ∀ i, P (impulse i) = Q (impulse i)) :
    P = Q := by
  refine lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top ?_
  intro i
  refine ContinuousLinearMap.ext fun z => ?_
  change P (lp.single 2 i z) = Q (lp.single 2 i z)
  have h : lp.single 2 i z = z • impulse i := by
    simpa only [impulse, smul_eq_mul, mul_one] using
      (lp.single_smul (E := fun _ : ι => ℂ) 2 i z (1:ℂ))
  rw [h, map_smul, map_smul, he]

/-- If D∘T is invertible and U parameterizes precisely ker D, then
the concatenated columns of T and U form a Riesz basis. -/
theorem basis_from_kernel [CompleteSpace H]
    {D : H →L[ℂ] J} {T : ℓ²(ι, ℂ) →L[ℂ] H} {U : ℓ²(κ, ℂ) →L[ℂ] H}
    (hT : ∃ W : ℓ²(ι, ℂ) ≃L[ℂ] J, D.comp T = W.toContinuousLinearMap)
    (hinj : Function.Injective U) (hker : ∀ f, D f = 0 ↔ ∃ b, U b = f) :
    ∃ V : ℓ²(ι ⊕ κ, ℂ) ≃L[ℂ] H,
      (∀ i, V (impulse (.inl i)) = T (impulse i)) ∧
      (∀ j, V (impulse (.inr j)) = U (impulse j)) := by
  obtain ⟨W, hW⟩ := hT
  have hD (x : ℓ²(ι, ℂ)) : D (T x) = W x := DFunLike.congr_fun hW x
  have hU (y : ℓ²(κ, ℂ)) : D (U y) = 0 := (hker _).mpr ⟨y, rfl⟩
  let R := T.coprod U
  have hr : Function.Injective R := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ he
    change T x + U y = T x' + U y' at he
    have hh := congrArg D he
    rw [map_add, map_add, hD, hD, hU, hU, add_zero, add_zero] at hh
    have h := W.injective hh
    subst x'
    rw [hinj (add_left_cancel he)]
  have hs : Function.Surjective R := by
    intro f
    let x := W.symm (D f)
    have h : D (f - T x) = 0 := by rw [map_sub, hD, W.apply_symm_apply, sub_self]
    obtain ⟨y, hy⟩ := (hker _).mp h
    refine ⟨(x, y), ?_⟩
    change T x + U y = f
    rw [hy, add_sub_cancel]
  let V := ContinuousLinearEquiv.ofBijective R (LinearMap.ker_eq_bot.mpr hr)
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨split.trans V, ?_, ?_⟩
  · intro i
    rw [ContinuousLinearEquiv.trans_apply, split_left]
    change T (impulse i) + U 0 = _
    rw [map_zero, add_zero]
  · intro j
    rw [ContinuousLinearEquiv.trans_apply, split_right]
    change T 0 + U (impulse j) = _
    rw [map_zero, zero_add]

/-- The extension step at the level of the actual L² equivalence. A
lower-dimensional starting set has zero measure; in that case U alone
is the desired basis. -/
theorem lift_basis [Countable κ] (hA : IsCompact A) (hΩ : IsCompact Ω)
    {v : E} (hv : v ≠ 0) (hsub : A ⊆ Ω) (hshift : ∀ x ∈ A, x+v ∈ Ω)
    {r : κ → E} {U : ℓ²(κ, ℂ) →L[ℂ] Lp ℂ 2 (μ.restrict Ω)}
    (hu : Synthesizes U r) (hinj : Function.Injective U)
    (hker : ∀ f : Lp ℂ 2 (μ.restrict Ω),
      (∀ᵐ x ∂μ.restrict A, f (x+v) = f x) ↔ ∃ b, U b = f)
    (hbase : μ A = 0 ∨ (interior A).Nonempty ∧ HasExponentialBasis (μ.restrict A)) :
    HasExponentialBasis (μ.restrict Ω) := by
  rcases hbase with hn | ⟨hi, Λ, hΛ, S₀, hS₀⟩
  · have hs : Function.Surjective U := by
      intro f
      exact (hker _).mp (by simp [Measure.restrict_eq_zero.mpr hn])
    let W := ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hs)
    exact Synthesizes.hasExponentialBasis (S := W) hu
  let : Countable Λ := hΛ
  obtain ⟨t, S, δ, hS, hd, hn⟩ := perturb_off_lattice (μ := μ) hA hv (t := Subtype.val)
    (S := S₀) hS₀
  obtain ⟨T, ht⟩ := extend_synthesis hA.measurableSet hi hΩ hS
  obtain ⟨D, hD⟩ := exists_difference μ hA.measurableSet hΩ.measurableSet hsub hshift
  have he : ∀ f, D f = 0 ↔ ∃ b, U b = f := by
    intro f
    rw [← hker, Lp.ext_iff]
    refine eventually_congr ?_
    filter_upwards [hD f, Lp.coeFn_zero ℂ 2 (μ.restrict A)] with x hy hz
    rw [hy, hz, Pi.zero_apply, sub_eq_zero]
  let a := fun i => rieszWave (t i) v - 1
  have ha : ∀ i, ‖a i‖ ≤ 2 := fun i =>
    (norm_sub_le _ _).trans (by rw [wave_norm, norm_one]; norm_num)
  obtain ⟨B, hB⟩ := exists_diagEquiv (by norm_num : (0:ℝ) ≤ 2) ha hd hn
  have hs : D.comp T = (B.trans S).toContinuousLinearMap := by
    apply impulse_ext
    intro i
    change D (T (impulse i)) = S (B (impulse i))
    rw [hB, map_smul]
    apply Lp.ext
    have hh := ae_mono (Measure.restrict_mono_set μ hsub) (ht i)
    filter_upwards [hD (T (impulse i)), hh, ae_restrict_mem hA.measurableSet,
      ae_add_mem hΩ.measurableSet (ht i) v A, Lp.coeFn_smul (a i) (S (impulse i)), hS i]
      with x h₁ h₂ hx h₃ h₄ h₅
    change S (impulse i) x = rieszWave (t i) x at h₅
    rw [h₁, h₂, h₃ (hshift x hx), h₄, Pi.smul_apply, smul_eq_mul, h₅, wave_add_right]
    unfold a
    ring
  obtain ⟨W, hwl, hwr⟩ := basis_from_kernel (D := D) (T := T) ⟨B.trans S, hs⟩ hinj he
  apply Synthesizes.hasExponentialBasis (S := W) (t := Sum.elim t r)
  intro j
  cases j with
  | inl i =>
    change ⇑(W (impulse (Sum.inl i))) =ᵐ[μ.restrict Ω] rieszWave (t i)
    rw [hwl]
    exact ht i
  | inr j =>
    change ⇑(W (impulse (Sum.inr j))) =ᵐ[μ.restrict Ω] rieszWave (r j)
    rw [hwr]
    exact hu j

end KiwiLean.R403.Riesz

