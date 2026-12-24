import KiwiLean.R403Plancherel

/-!
# R403 §5: a twisted trace identity

The Fourier conjugate of an operator commutes with the twisted multipliers.
Their two columns on scalar packets are continuous fields of vectors, dense
in the relevant fibres. No trace, kernel relation or adjoint-norm identity is
assumed. We test the commutation on two packets, use continuity to evaluate
a Fourier transform at zero, and prove that the Fourier transforms of the
two columns (taken with opposite signs) have equal norms almost everywhere.

This version requires *both* columns in L², as available from the two
independent area evaluations in §6.
-/

open Filter MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Trace

variable {L H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Sec" => Lp H 2 (volume : Measure L)


/-- Decomposability evaluated only on scalar packets times the chosen vector. -/
def Column (T : Sec →L[ℂ] Sec) (v : H) (a : Sec) : Prop :=
  ∀ φ : 𝓢(L, ℂ), ∀ᵐ s, T (𝓕⁻ (packet φ v)) s = 𝓕⁻ φ s • a s

/-- The only properties needed of the twisted multiplication operators R_i.
For the manuscript one takes B_i(x) = U_x b_i and D_i(x) = U_x (conj b_i),
where b_i run through a countable dense set of bounded invariant sections. -/
structure Covariance (T : Sec →L[ℂ] Sec) (v : H) where
  B : ℕ → L → H
  D : ℕ → L → H
  continuous_B : ∀ i, Continuous (B i)
  continuous_D : ∀ i, Continuous (D i)
  dense_B : DenseRange (fun i ↦ B i 0)
  dense_D : ∀ x, DenseRange (fun i ↦ D i x)
  lengths : ∀ i x, ‖D i x‖ = ‖B i 0‖
  R : ℕ → Sec →L[ℂ] Sec
  acts : ∀ i (φ : 𝓢(L, ℂ)), ∀ᵐ x, R i (packet φ v) x = φ x • B i x
  adjoint_acts : ∀ i (ψ : 𝓢(L, ℂ)), ∀ᵐ x, star (R i) (packet ψ v) x = ψ x • D i x
  commutes : ∀ i (f : Sec), 𝓕 (T (𝓕⁻ (R i f))) = R i (𝓕 (T (𝓕⁻ f)))

variable {T : Lp H 2 (volume : Measure L) →L[ℂ] Lp H 2 (volume : Measure L)}
    {v : H} {a g : Lp H 2 (volume : Measure L)}

namespace Covariance

variable (C : Covariance T v)

/-- Exact matrix coefficient of the Fourier commutator. -/
theorem commutation_pair (i : ℕ) (f y : Sec) :
    ⟪T (𝓕⁻ f), 𝓕⁻ (star (C.R i) y)⟫ = ⟪C.R i f, 𝓕 (star T (𝓕⁻ y))⟫ := by
  rw [← move_fourier, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← C.commutes, move_fourier,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.star_eq_adjoint]
  rw [← Lp.inner_fourier_eq (𝓕⁻ (C.R i f)), fourier_fourierInv_eq]

/-- The L¹ product on the left and the continuous representative on the
right are determined by testing against the first packet. -/
theorem tested_pair (ha : Column T v a) (hg : Column (star T) v g)
    (i : ℕ) (ψ φ : 𝓢(L, ℂ)) (hφ : ∀ x, conj (φ x) = φ x) :
    (∫ s, 𝓕 φ s * ⟪a s, (𝓕⁻ (star (C.R i) (packet ψ v)) : Sec) s⟫) =
      ∫ x, φ x * ⟪C.B i x, 𝓕 (fun s ↦ 𝓕⁻ ψ s • g s) x⟫ := by
  have hr := plancherel_repr (star T (𝓕⁻ (packet ψ v)))
    (integrable_twist (𝓕⁻ ψ) g) (hg ψ)
  calc
    _ = ⟪T (𝓕⁻ (packet φ v)), 𝓕⁻ (star (C.R i) (packet ψ v))⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha φ] with s hs
      simp only [hs, inner_smul_left, conj_inv hφ]
    _ = _ := by
      rw [C.commutation_pair, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [C.acts i φ, hr] with x hx hy
      simp only [hx, hy, inner_smul_left, hφ]

/-- At zero we read an untwisted Fourier coefficient. Continuity here
is essential: a mere almost-everywhere identity would not suffice. -/
theorem pairing_at_zero (ha : Column T v a) (hg : Column (star T) v g)
    (i : ℕ) (ψ : 𝓢(L, ℂ)) :
    ⟪𝓕 a, star (C.R i) (packet ψ v)⟫ = ⟪C.B i 0, ∫ s, 𝓕⁻ ψ s • g s⟫ := by
  let A (s : L) := ⟪a s, (𝓕⁻ (star (C.R i) (packet ψ v)) : Sec) s⟫
  let G (s : L) := 𝓕⁻ ψ s • g s
  have hA : Integrable A := L2.integrable_inner _ _
  have hG : Integrable G := integrable_twist _ _
  have h₁ := classical_continuous hA
  have h₂ : Continuous (fun x ↦ ⟪C.B i x, 𝓕 G x⟫) :=
    (C.continuous_B i).inner (classical_continuous hG)
  have he : 𝓕 A = (fun x ↦ ⟪C.B i x, 𝓕 G x⟫) := by
    refine Measure.eq_of_ae_eq (schwartz_ext h₁.locallyIntegrable h₂.locallyIntegrable ?_) h₁ h₂
    intro φ hφ
    rw [← classical_pair hA]
    exact C.tested_pair ha hg i ψ φ hφ
  have hz := congrFun he 0
  rw [classical_zero, classical_zero] at hz
  rw [move_fourier, L2.inner_def]
  exact hz

/-- Uniqueness against the second packet gives the kernel relation without
selecting representatives for a jointly translated measurable kernel. -/
theorem coefficient_ae (ha : Column T v a) (hg : Column (star T) v g) (i : ℕ) :
    ∀ᵐ x, ⟪(𝓕 a : Sec) x, C.D i x⟫ = ⟪C.B i 0, (𝓕⁻ g : Sec) x⟫ := by
  let k : Sec := 𝓕 a
  let h : Sec := 𝓕⁻ g
  have hu : MemLp (fun x ↦ ⟪k x, C.D i x⟫) 2 := by
    refine (Lp.memLp k).of_le_mul (c := ‖C.B i 0‖)
      ((Lp.aestronglyMeasurable k).inner (C.continuous_D i).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x ↦ by
      simpa only [C.lengths, mul_comm] using norm_inner_le_norm (𝕜 := ℂ) (k x) (C.D i x)
  have hw : MemLp (fun x ↦ ⟪C.B i 0, h x⟫) 2 := by
    refine (Lp.memLp h).of_le_mul (c := ‖C.B i 0‖)
      (aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable h)) ?_
    exact Eventually.of_forall fun x ↦ norm_inner_le_norm _ _
  apply schwartz_ext (hu.locallyIntegrable (by norm_num)) (hw.locallyIntegrable (by norm_num))
  intro ψ _
  calc
    _ = ⟪𝓕 a, star (C.R i) (packet ψ v)⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [C.adjoint_acts i ψ] with x hx
      simp only [hx, inner_smul_right, smul_eq_mul, k]
    _ = _ := by
      rw [C.pairing_at_zero ha hg, plancherel_inv_pair, ← integral_inner (integrable_twist ψ h)]
      simp only [inner_smul_right, smul_eq_mul]

omit [CompleteSpace H] in
/-- Equality on two dense families of matching lengths determines the norm. -/
lemma equal_norms {u w : H} {b d : ℕ → H}
    (hb : DenseRange b) (hd : DenseRange d)
    (hlen : ∀ i, ‖d i‖ = ‖b i‖)
    (ht : ∀ i, ⟪u, d i⟫ = ⟪b i, w⟫) : ‖u‖ = ‖w‖ := by
  have hu : ‖⟪u, u⟫‖ ≤ ‖u‖ * ‖w‖ := by
    apply hd.induction_on (p := fun z ↦ ‖⟪u, z⟫‖ ≤ ‖z‖ * ‖w‖) u
    · exact isClosed_le (by fun_prop) (by fun_prop)
    intro i
    rw [ht, hlen]
    exact norm_inner_le_norm _ _
  have hw : ‖⟪w, w⟫‖ ≤ ‖u‖ * ‖w‖ := by
    apply hb.induction_on (p := fun z ↦ ‖⟪z, w⟫‖ ≤ ‖u‖ * ‖z‖) w
    · exact isClosed_le (by fun_prop) (by fun_prop)
    intro i
    rw [← ht, ← hlen]
    exact norm_inner_le_norm _ _
  simp [inner_self_eq_norm_sq_to_K] at hu hw
  nlinarith [sq_nonneg (‖u‖ - ‖w‖)]

include C in
/-- Plancherel trace for the constant-vector column and its adjoint column. -/
theorem trace_eq (ha : Column T v a) (hg : Column (star T) v g) :
    ‖a‖ = ‖g‖ := by
  have h : ∀ᵐ x, ‖(𝓕 a : Sec) x‖ = ‖(𝓕⁻ g : Sec) x‖ := by
    filter_upwards [ae_all_iff.mpr (C.coefficient_ae ha hg)] with x hx
    exact equal_norms C.dense_B (C.dense_D x) (fun i ↦ C.lengths i x) hx
  have hfg : ‖(𝓕 a : Sec)‖ = ‖(𝓕⁻ g : Sec)‖ :=
    le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ he ↦ he.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ he ↦ he.ge))
  rw [Lp.norm_fourier_eq, ← Lp.norm_fourier_eq (𝓕⁻ g), fourier_fourierInv_eq] at hfg
  exact hfg

#print axioms coefficient_ae
#print axioms trace_eq

end Covariance

end KiwiLean.R403.Trace
