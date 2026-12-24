import KiwiLean.R403PhaseSupport

/-! R403 §4: the normal-phase multiplier is a partial isometry from
the invariant subspace onto the selected normal eigenspace. The
calculation identifies its final orthogonal projection. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal lp ComplexInnerProductSpace ComplexConjugate Classical

namespace KiwiLean.R403.NormalPhase

local notation "adj" => ContinuousLinearMap.adjoint

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem adjoint_mul_of_ae {u : X → ℂ}
    {L C : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hL : ∀ f, ∀ᵐ x ∂μ, L f x = u x * f x)
    (hC : ∀ f, ∀ᵐ x ∂μ, C f x = conj (u x) * f x) :
    adj L = C := by
  ext g : 1
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hL f,hC g] with x hf hg
  rw [hf,hg]
  simp only [RCLike.inner_apply, map_mul, mul_assoc]
  ring

theorem phase_multiplier_projection
    (F S : Submodule ℂ (Lp ℂ 2 μ)) [F.HasOrthogonalProjection]
    [S.HasOrthogonalProjection] [CompleteSpace F] [SeparableSpace S]
    (τ : I → X → X) (χ : I → ℂ)
    (mp : ∀ i, QuasiMeasurePreserving (τ i) μ μ) (hc : ∀ i, ‖χ i‖ = 1)
    (inv : ∀ f : Lp ℂ 2 μ, f ∈ F ↔ ∀ i, ∀ᵐ x ∂μ, f (τ i x) = f x)
    (eig : ∀ f : Lp ℂ 2 μ, f ∈ S ↔ ∀ i, ∀ᵐ x ∂μ, f (τ i x) = χ i * f x) :
    ∃ (u : X → ℂ) (U : F →L[ℂ] Lp ℂ 2 μ),
      Measurable u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      (∀ i, ∀ᵐ x ∂μ, u (τ i x) = χ i * u x) ∧
      (∀ f, ∀ᵐ x ∂μ, U f x = u x * (f : Lp ℂ 2 μ) x) ∧
      U ∘L adj U = S.starProjection := by
  obtain ⟨u,um,bound,acts,support⟩ :=
    exists_phase_support S τ χ mp hc (fun g => (eig g).mp g.2)
  obtain ⟨L,hL⟩ := Band.multiplier (μ := μ) um (Eventually.of_forall bound)
  obtain ⟨C,hC⟩ := Band.multiplier (μ := μ) (m := fun x => conj (u x)) (Complex.continuous_conj.measurable.comp um)
    (Eventually.of_forall (fun x => by simpa only [Complex.norm_conj] using bound x))
  have adjLC : adj L = C := adjoint_mul_of_ae hL hC
  let U := L.comp F.subtypeL
  have maps (f : F) : U f ∈ S := by
    apply (eig (U f)).mpr
    intro i
    filter_upwards [hL (f : Lp ℂ 2 μ), (mp i).ae_eq_comp (hL (f : Lp ℂ 2 μ)),
      acts i,(inv f).mp f.2 i] with x hx hτ hu hf
    change (L (f : Lp ℂ 2 μ)) (τ i x) = χ i * (L (f : Lp ℂ 2 μ)) x
    change (L (f : Lp ℂ 2 μ)) (τ i x) = u (τ i x) * (f : Lp ℂ 2 μ) (τ i x) at hτ
    rw [hτ,hx,hu,hf,mul_assoc]
  have pre (g : S) : C (g : Lp ℂ 2 μ) ∈ F := by
    apply (inv (C (g : Lp ℂ 2 μ))).mpr
    intro i
    filter_upwards [hC (g : Lp ℂ 2 μ), (mp i).ae_eq_comp (hC (g : Lp ℂ 2 μ)),
      acts i,(eig g).mp g.2 i] with x hx hτ hu hg
    change (C (g : Lp ℂ 2 μ)) (τ i x) =
      conj (u (τ i x)) * (g : Lp ℂ 2 μ) (τ i x) at hτ
    rw [hτ,hx,hu,hg,map_mul]
    have hunit : χ i * conj (χ i) = 1 := by
      simp only [Complex.mul_conj',hc i, Complex.ofReal_one,one_pow]
    calc
      _ = ((χ i * conj (χ i)) * conj (u x)) * (g : Lp ℂ 2 μ) x := by ring
      _ = _ := by rw [hunit,one_mul]
  have lift_final (g : S) : L (C (g : Lp ℂ 2 μ)) = g := by
    apply Lp.ext
    filter_upwards [hL (C (g : Lp ℂ 2 μ)),hC (g : Lp ℂ 2 μ), support g]
      with x hl hc hs
    rw [hl,hc,← mul_assoc,hs]
  have fixed (g : S) : U (adj U (g : Lp ℂ 2 μ)) = g := by
    have e : adj F.subtypeL (C (g : Lp ℂ 2 μ)) = ⟨C (g : Lp ℂ 2 μ), pre g⟩ := by
      apply ext_inner_left ℂ
      intro f
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl
    change L ((adj (L.comp F.subtypeL) (g : Lp ℂ 2 μ) : F) : Lp ℂ 2 μ) = g
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,adjLC,e]
    exact lift_final g
  refine ⟨u,U,um,bound,acts,fun f => hL f,?_⟩
  ext x : 1
  change U (adj U x) = S.starProjection x
  symm
  apply S.eq_starProjection_of_mem_of_inner_eq_zero (maps _)
  intro w hw
  change ⟪x - U (adj U x), w⟫ = 0
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right]
  have ee : U (adj U w) = w := fixed ⟨w,hw⟩
  rw [ContinuousLinearMap.adjoint_inner_left,ee,sub_self]

#print axioms phase_multiplier_projection

end KiwiLean.R403.NormalPhase
