import KiwiLean.R403PacketTests
import KiwiLean.R403AllColumns
import KiwiLean.R403BoundedInvariantProduct
import KiwiLean.R403MultiplierBound

/-! # The multiplicative test family on the larger invariant space

A bounded coefficient invariant under α gives a translated multiplication
on both section spaces. We record both directions of the inclusion law
to make adjoint closure algebraic. Products are literal pointwise products.
-/

set_option autoImplicit false

open Set Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer.Action

open Trace

local notation "adj" => ContinuousLinearMap.adjoint

variable {E X I L : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {α : I → E} {t : L →L[ℝ] E}

local notation "H" => Lp ℂ 2 μ
local notation "G" => normalSpace a α 0

/-- A paired twist, expressed before and after the Fourier transform. -/
def TwistTest (a : Action E μ) (α : I → E) (t : L →L[ℝ] E)
    (K : Sections L (normalSpace a α 0) →L[ℂ] Sections L H) (R : EndSec L (normalSpace a α 0)) (Y : EndSec L H) : Prop :=
  ∃ (b : H) (C : ℝ) (N : EndSec L (normalSpace a α 0)) (Z : EndSec L H),
    b ∈ (normalSpace a α 0) ∧ 0 ≤ C ∧ (∀ᵐ ω ∂μ, ‖b ω‖ ≤ C) ∧ TwistsBy a t b Z ∧
    (∀ f, K (N f) = Z (K f)) ∧ (∀ g, adj K (Z g) = N (adj K g)) ∧
    R = physical N ∧ Y = physical Z

namespace TwistTest
variable {K : Sections L (normalSpace a α 0) →L[ℂ] Sections L (Lp ℂ 2 μ)}

private lemma physical_one {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [CompleteSpace D] : physical (1 : EndSec L D) = 1 := by
  ext1 f
  rw [physical_apply,one_apply_eq_self,fourierInv_fourier_eq,one_apply_eq_self]

private lemma physical_mul {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [CompleteSpace D] (R S : EndSec L D) : physical (R*S) = physical R * physical S := by
  ext1 f
  rw [physical_apply,mul_apply_eq_comp,mul_apply_eq_comp,physical_apply,physical_apply,
    fourier_fourierInv_eq]

theorem ident {v : G} (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1) :
    TwistTest a α t K 1 1 := by
  refine ⟨v,1,1,1,v.2,zero_le_one,?_,?_,fun _ => rfl,fun _ => rfl,
    physical_one.symm,physical_one.symm⟩
  · filter_upwards [hv] with ω he
    rw [he,norm_one]
  intro f
  refine Eventually.of_forall fun x => ?_
  filter_upwards [a.coe_koopman (t x) v,(a.preserving (t x)).quasiMeasurePreserving.ae hv]
    with ω h₁ h₂
  rw [h₁,h₂,one_mul]
  rfl

omit [InnerProductSpace ℝ E] in
private theorem product {b c u : H} (hu : ∀ᵐ ω ∂μ, u ω = b ω * c ω) (y : E) :
    ∀ᵐ ω ∂μ, a.koopman y u ω = a.koopman y b ω * a.koopman y c ω := by
  filter_upwards [a.coe_koopman y u,a.coe_koopman y b,a.coe_koopman y c,
    (a.preserving y).quasiMeasurePreserving.ae hu] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

set_option maxHeartbeats 550000 in
theorem mul [IsFiniteMeasure μ] {R X S Y}
    (h : TwistTest a α t K R X) (k : TwistTest a α t K S Y) :
    TwistTest a α t K (R*S) (X*Y) := by
  obtain ⟨b,C,N,Z,hb,hC,hb',hz,hk,hk',rfl,rfl⟩ := h
  obtain ⟨c,D,M,V,hc,hD,hc',hv,hm,hm',rfl,rfl⟩ := k
  let u := (memLp_bounded_product b c hC hb' hc').toLp _
  have hu : ∀ᵐ ω ∂μ, u ω = b ω * c ω := MemLp.coeFn_toLp _
  refine ⟨u,C*D,N*M,Z*V,?_,mul_nonneg hC hD,?_,?_,?_,?_,
    (physical_mul _ _).symm,(physical_mul _ _).symm⟩
  · apply (mem_invariants_iff a α _).mpr
    intro i
    apply Lp.ext
    have hh := product (a := a) hu (α i)
    rw [(mem_invariants_iff a α _).mp hb i, (mem_invariants_iff a α _).mp hc i] at hh
    exact EventuallyEq.trans hh (EventuallyEq.symm hu)
  · filter_upwards [hu,hb',hc'] with ω he h₁ h₂
    rw [he,norm_mul]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) hC
  · intro f
    rw [mul_apply_eq_comp]
    filter_upwards [hz (V f),hv f] with x h₁ h₂
    filter_upwards [h₁,h₂,product (a := a) hu (t x)] with ω he hf hg
    rw [he,hf,hg,mul_assoc]
  · intro f
    exact (hk (M f)).trans (congrArg Z (hm f))
  · intro f
    exact (hk' (V f)).trans (congrArg N (hm' f))

private theorem adjoint_laws {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {J : A →L[ℂ] B} {U : A →L[ℂ] A} {V : B →L[ℂ] B}
    (hu : ∀ f, J (U f) = V (J f)) (hv : ∀ g, adj J (V g) = U (adj J g)) :
    (∀ f, J (adj U f) = adj V (J f)) ∧ ∀ g, adj J (adj V g) = adj U (adj J g) := by
  have he : J ∘L U = V ∘L J := ContinuousLinearMap.ext hu
  have he' : adj J ∘L V = U ∘L adj J := ContinuousLinearMap.ext hv
  have h₁ := congrArg (fun T : B →L[ℂ] A => adj T) he'.symm
  have h₂ := congrArg (fun T : A →L[ℂ] B => adj T) he.symm
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint] at h₁ h₂
  exact ⟨fun f => congrArg (fun T : A →L[ℂ] B => T f) h₁,
    fun g => congrArg (fun T : B →L[ℂ] A => T g) h₂⟩

theorem adjoint {R X} (h : TwistTest a α t K R X) :
    TwistTest a α t K (adj R) (adj X) := by
  obtain ⟨b,C,N,Z,hb,hC,hb',hz,hk,hk',rfl,rfl⟩ := h
  refine ⟨star b,C,adj N,adj Z,?_,hC,?_,hz.adjoint,?_,?_,physical_adjoint _,physical_adjoint _⟩
  · simp only [normalSpace_iff,normalWeight,inner_zero_right,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,one_mul] at hb ⊢
    intro i
    filter_upwards [Lp.coeFn_star b,hb i,
      (a.preserving (α i)).quasiMeasurePreserving.ae (Lp.coeFn_star b)] with ω he hi h'
    rw [h',he,Pi.star_apply,Pi.star_apply,hi]
  · filter_upwards [Lp.coeFn_star b,hb'] with ω he hi
    rw [he,Pi.star_apply,norm_star]
    exact hi
  · exact (adjoint_laws (J := K) (U := N) (V := Z) hk hk').1
  · exact (adjoint_laws (J := K) (U := N) (V := Z) hk hk').2

theorem paired [IsFiniteMeasure μ] {v : G} (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1) :
    PairedTests (TwistTest a α t K) :=
  ⟨ident hv,fun _ _ _ _ => mul,fun _ _ => adjoint⟩

theorem sample [IsFiniteMeasure μ] {v : G} (D : PacketData a G v t)
    (hk : Acts K (fun _ => (G).subtypeL)) (i : ℕ) :
    TwistTest a α t K (physical (D.toTracePackets.R i)) (D.toTracePackets.X i) := by
  refine ⟨D.b i 0, ‖D.M i 0‖ + 1,D.R i,D.Z i,(D.b i 0).2,by positivity,
    multiplier_coefficient_bound (D.mul i 0),D.twistsBy i,D.inclusion K hk i,
    D.phase_adjoint (fun _ => 1) (G).subtypeL ?_ K hk i,rfl,rfl⟩
  exact fun _ => Eventually.of_forall fun _ => (one_mul _).symm

end TwistTest
end KiwiLean.R403.Transfer.Action
