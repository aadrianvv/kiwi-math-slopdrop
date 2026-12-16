import KiwiLean.R404.TriangularArmBootstrap
import KiwiLean.R404.TriangularMultipointArmPower

/-!
# Small physical radii for the multi-arm bootstrap

The choice of radius is uniform over all paths with the same limiting
parameter. The R-dependent point beyond which it works need not be
uniform over the paths. No near-critical one-arm or circuit input is
used for this step.
-/

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace Pivotal

structure Ready (p : Icc (0:ℝ) 1) (r K M D : ℝ) : Prop where
  range : |(p:ℝ)-(critical:ℝ)| ≤ 1/4
  budget : |(p:ℝ)-(critical:ℝ)| *
    (pivotalSumConstant (completeCoeff M D K)*r^(3/4:ℝ)) ≤ 1
  multi : ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ paramSpan p → MultiPower q r K

theorem Ready.half {p : Icc (0:ℝ) 1} {r K M D : ℝ} (h : Ready p r K M D)
    (env : CriticalEnvelope M D) (hk : 1 ≤ K) :
    halfArm p r M := by
  intro u hu hur
  exact env.point_bootstrap hk h.range h.budget h.multi u hu (by linarith)
    p ⟨min_le_right _ _,le_max_right _ _⟩

end Pivotal

variable {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
  {f : σ → NearCriticalMultipointPath z o lam} {b₀ K M D : ℝ}

def MultipointMultiPower (f : σ → NearCriticalMultipointPath z o lam) (b₀ K : ℝ) : Prop :=
  ∀ j b, 0<b → b<2*b₀ → ∀ᶠ R in atTop,
    ∀ q : Set.Icc (0:ℝ) 1, (q:ℝ) ∈ Pivotal.paramSpan ((f j).p R) →
      Pivotal.MultiPower q (b*R) K

def MultipointReady (f : σ → NearCriticalMultipointPath z o lam) (b₀ K M D : ℝ) : Prop :=
  ∀ j b, 0<b → b<2*b₀ → ∀ᶠ R in atTop,
    Pivotal.Ready ((f j).p R) (b*R) K M D

theorem MultipointMultiPower.ready (multi : MultipointMultiPower f b₀ K)
    (hb₀ : 0 < b₀) (hk : 1 ≤ K) (M D : ℝ) :
    ∃ d ∈ Ioc (0:ℝ) b₀, MultipointReady f d K M D := by
  let L := |lam| + 1
  let B := Pivotal.pivotalSumConstant (Pivotal.completeCoeff M D K)
  have nn : 0 ≤ B := Pivotal.pivotalSumConstant_nonneg
    ((zero_le_one.trans hk).trans (Pivotal.completeCoeff_ge _ _ _))
  have exp : 0 < (3/4:ℝ) := by norm_num
  have hc : Continuous (fun x : ℝ => L*B*x^(3/4:ℝ)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr exp.le))
  obtain ⟨u,hu,lim⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := 0)) 1 zero_lt_one
  have decay : Tendsto (fun x : ℝ => L*x^(-(3/4:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop exp).const_mul L
  refine ⟨min b₀ (u/2),⟨lt_min hb₀ (half_pos hu),min_le_left _ _⟩,?_⟩
  intro j b hb hbd
  have small : b < u := by linarith only [hbd,min_le_right b₀ (u/2)]
  have l := lim (show dist b (0:ℝ) < u by simpa [Real.dist_eq,abs_of_pos hb] using small)
  simp only [Real.dist_eq,Real.zero_rpow exp.ne',mul_zero,sub_zero] at l
  have cost : L*B*b^(3/4:ℝ) ≤ 1 := (le_abs_self _).trans l.le
  filter_upwards [multi j b hb (by linarith only [hbd,min_le_left b₀ (u/2)]),
    (f j).parameter_window_eventually,eventually_gt_atTop (0:ℝ),
    decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))]
    with R arm par hR close
  refine ⟨par.trans close.le,?_,arm⟩
  calc
    _ ≤ L*R^(-(3/4:ℝ)) * (B*(b*R)^(3/4:ℝ)) :=
      mul_le_mul_of_nonneg_right par (mul_nonneg nn (Real.rpow_nonneg (by positivity) _))
    _ = L*B*b^(3/4:ℝ) := by
      rw [Real.mul_rpow hb.le hR.le,Real.rpow_neg hR.le]
      have h := Real.rpow_pos_of_pos hR (3/4:ℝ)
      field_simp
    _ ≤ 1 := cost

theorem MultipointReady.armPower (ready : MultipointReady f b₀ K M D)
    (env : Pivotal.CriticalEnvelope M D) (hk : 1 ≤ K) :
    MultipointArmPowerInputs f b₀ (Pivotal.completeCoeff M D K) := by
  intro j b hb hd
  filter_upwards [ready j b hb hd] with R h
  exact env.bootstrap hk h.range h.budget h.multi

theorem MultipointOrdinaryInputs.restrict {d : ℝ} {q Karm : ℝ≥0}
    (h : MultipointOrdinaryInputs f b₀ q Karm) (hd : d ≤ b₀) :
    MultipointOrdinaryInputs f d q Karm where
  circuit j b hb hbd := h.circuit j b hb (hbd.trans_le hd)
  armRatio j b δ ν hn h₁ h₂ hbd := h.armRatio j b δ ν hn h₁ h₂ (hbd.trans_le hd)

end
end KiwiLean.R404.Triangular
