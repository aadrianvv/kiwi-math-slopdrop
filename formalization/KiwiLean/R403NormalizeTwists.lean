import KiwiLean.R403FrequencyMove
import KiwiLean.R403TwistTest

/-! # The translated α-invariant coefficients are closed under common modulation

In frequency space the conjugate is again the multiplication operator
supplied by the coefficient, now translated by the negative of the
shift. Translation commutes with the normal action and preserves bounds.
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

namespace TwistTest
variable {K : Sections L (normalSpace a α 0) →L[ℂ] Sections L (Lp ℂ 2 μ)}

omit [InnerProductSpace ℝ E] in
private theorem move_bounded {b : H} {C : ℝ} (hb : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ C) (y : E) :
    ∀ᵐ ω ∂μ, ‖a.koopman y b ω‖ ≤ C := by
  filter_upwards [a.coe_koopman y b,(a.preserving y).quasiMeasurePreserving.ae hb] with ω he h
  rwa [he]

private theorem move_coefficient {Z : EndSec L H} {b : H} (hz : TwistsBy a t b Z) (q : L) :
    TwistsBy a t (a.koopman (-(t q)) b) (freqMove q * Z * freqMove (-q)) := by
  intro f
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  filter_upwards [freqMove_ae q (Z (freqMove (-q) f)),
    (freq_preserving q).quasiMeasurePreserving.ae (hz (freqMove (-q) f)),
    (freq_preserving q).quasiMeasurePreserving.ae (freqMove_ae (-q) f)]
      with x h₁ h₂ h₃
  rw [h₁, ← a.koopman_add,← sub_eq_add_neg, ← map_sub]
  rw [h₃,sub_neg_eq_add,sub_add_cancel] at h₂
  exact h₂

set_option maxHeartbeats 850000 in
theorem normalize (hk : Acts K (fun _ => (G).subtypeL))
    (y : L) (s : EndSec L G) (x : EndSec L H) (hs : Modulates s y) (hx : Modulates x y)
    (R : EndSec L G) (Y : EndSec L H) (h : TwistTest a α t K R Y) :
    ∃ R' Y', TwistTest a α t K R' Y' ∧ s * R = R' * s ∧ x * Y = Y' * x := by
  obtain ⟨b,C,N,Z,hb,hC,hb',hz,hi,hi',rfl,rfl⟩ := h
  let q := (2 * π)⁻¹ • y
  refine ⟨_,_,?_,hs.normalize N,hx.normalize Z⟩
  refine ⟨a.koopman (-(t q)) b,C,freqMove q * N * freqMove (-q),freqMove q * Z * freqMove (-q),
    invariants_koopman_mem a α _ hb _,hC,move_bounded hb' _,move_coefficient hz q,?_,?_,rfl,rfl⟩
  · intro f
    exact (hk.move q (N (freqMove (-q) f))).trans (congrArg (freqMove q)
      ((hi (freqMove (-q) f)).trans (congrArg Z (hk.move (-q) f))))
  · intro g
    exact (hk.adjoint_of_const.move q (Z (freqMove (-q) g))).trans (congrArg (freqMove q)
      ((hi' (freqMove (-q) g)).trans (congrArg N (hk.adjoint_of_const.move (-q) g))))

end TwistTest
end KiwiLean.R403.Transfer.Action
