import KiwiLean.R403NormalBandEnergy

/-! The maximal unit phase is a partial isometry from the actual
zero-character Koopman invariants onto the joint normal spectral level. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E G X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] {μ : Measure X}

local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint

theorem FullNormalPhase.into_normal_level
    {a : Action E μ} {t : G →L[ℝ] E} {g : G}
    (iso : ∀ x y, inner ℝ (t x) (t y) = inner ℝ x y)
    (U : FullNormalPhase a (t : G → E) (t g))
    {P : Set E → H →L[ℂ] H} (spectral : Spectral P)
    (self : ∀ A, MeasurableSet A → IsStarProjection (P A)) (moments : HasMoments P a.koopman) :
    ∃ (_ : CompleteSpace (normalSpace a (t : G → E) 0)),
      ∃ V : (normalSpace a (t : G → E) 0) →L[ℂ] H,
        (∀ f, ∀ᵐ ω ∂μ, V f ω = U.phase ω * (f : H) ω) ∧
        V ∘L adj V = P {θ | t.adjoint θ = g} := by
  let F := normalSpace a (t : G → E) 0
  let S := normalSpace a (t : G → E) (t g)
  let cF : CompleteSpace F := (normalSpace_isClosed a (t : G → E) 0).completeSpace_coe
  let : CompleteSpace F := cF
  have inv (f : F) : ∀ i, ∀ᵐ ω ∂μ, (f : H) (a.τ (t i) ω) = (f : H) ω := by
    simpa [normalWeight] using (normalSpace_iff a (t : G → E) 0 f).mp f.2
  obtain ⟨L,hL⟩ := Band.multiplier U.measurable (Eventually.of_forall U.bound)
  let V := L.comp F.subtypeL
  have act (f : F) : ∀ᵐ ω ∂μ, V f ω = U.phase ω * (f : H) ω := hL f
  have range (f : F) : V f ∈ S := by
    apply (normalSpace_iff a (t : G → E) (t g) (V f)).mpr
    intro i
    filter_upwards [act f,(a.preserving (t i)).quasiMeasurePreserving.ae_eq_comp (act f),
      inv f i,U.eigen i] with ω hl hr hi hu
    change V f (a.τ (t i) ω) = U.phase (a.τ (t i) ω) * (f : H) (a.τ (t i) ω) at hr
    rw [hr,hl,hi,hu,mul_assoc]
  have fixed (g' : H) (hg : g' ∈ S) : V (adj V g') = g' := by
    obtain ⟨b,hb,hb₁,hb₂⟩ := FullNormalPhase.preimage a (t : G → E) U g' hg
    let b' : F := ⟨b,hb⟩
    have e : adj V g' = b' := by
      apply ext_inner_left ℂ
      intro f
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪V f, g'⟫ = ⟪(f : H), b⟫
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [act f,hb₁] with ω h₁ h₂
      rw [h₁,h₂]
      simp only [RCLike.inner_apply,map_mul,mul_assoc]
      ring
    rw [e]
    apply Lp.ext
    filter_upwards [act b',hb₂] with ω hv hgω
    exact hv.trans hgω
  have closedS : IsClosed (S : Set H) := normalSpace_isClosed a (t : G → E) (t g)
  let : CompleteSpace S := closedS.completeSpace_coe
  have proj : V ∘L adj V = S.starProjection := by
    ext x : 1
    change V (adj V x) = S.starProjection x
    symm
    apply S.eq_starProjection_of_mem_of_inner_eq_zero (range _)
    intro w hw
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
    rw [fixed w hw,sub_self]
  have hm : MeasurableSet {θ | t.adjoint θ = g} :=
    (isClosed_eq t.adjoint.continuous continuous_const).measurableSet
  have he : S = (P {θ | t.adjoint θ = g}).range := a.normalSpace_eq_range t spectral
    (fun A hA => (self A hA).isSelfAdjoint) moments iso g
  have ptr : S.starProjection = P {θ | t.adjoint θ = g} := by
    ext x : 1
    apply S.eq_starProjection_of_mem_of_inner_eq_zero
    · exact he.symm ▸ ⟨x,rfl⟩
    · intro w hw
      have m : w ∈ (P {θ | t.adjoint θ = g}).range := he ▸ hw
      obtain ⟨y,hy⟩ := m
      change P {θ | t.adjoint θ = g} y = w at hy
      have fixw : P {θ | t.adjoint θ = g} w = w := by
        rw [← hy]
        exact congrArg (fun A : H →L[ℂ] H => A y) (spectral.idempotent hm)
      rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, (self _ hm).isSelfAdjoint.star_eq,fixw,sub_self]
  exact ⟨cF,V,act,proj.trans ptr⟩

#print axioms FullNormalPhase.into_normal_level

end KiwiLean.R403.Transfer.Action
