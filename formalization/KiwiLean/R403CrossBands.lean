import KiwiLean.R403ColumnProbes
import KiwiLean.R403FilterLimit

/-!
# R403 Part II §3: spectral separation gives crossed Gram orthogonality

The two Gram matrices are tested against the separating probes. Each
scalar test is a mixed bounded pairing, hence the two matrices are
separated by an integrable Fourier filter and its adjoint.
-/
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Cotlar
local notation "adjoint" => ContinuousLinearMap.adjoint

def reverse (k : ℝ → ℂ) (t : ℝ) : ℂ := conj (k (-t))

lemma reverse_integrable {k : ℝ → ℂ} (hk : Integrable k) : Integrable (reverse k) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hk.comp_neg

lemma reverse_symbol (k : ℝ → ℂ) (x : ℝ) : symbol (reverse k) x = conj (symbol k x) := by
  unfold symbol
  rw [← integral_neg_eq_self (fun t ↦ reverse k t * tone x t) volume, ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun t ↦ ?_
  simp [reverse, tone, ← Complex.exp_conj]

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H} {U : ℝ → H →L[ℂ] H} {V : ℝ → F →L[ℂ] F}

theorem Flow.reverse_inner (h : Flow V) {k : ℝ → ℂ} (hk : Integrable k) (x y : F) :
    ⟪smooth V k x,y⟫ = ⟪x,smooth V (reverse k) y⟫ := by
  rw [← inner_conj_symm, smooth, smooth, ← integral_inner (h.integrable hk x),
    ← integral_inner (h.integrable (reverse_integrable hk) y), ← integral_conj,
    ← integral_neg_eq_self (fun t ↦ ⟪x,reverse k t • V t y⟫) volume]
  apply integral_congr_ae
  refine Eventually.of_forall fun t ↦ ?_
  simp only [reverse, neg_neg, inner_smul_right, map_mul, inner_conj_symm,
    ← h.adj (-t), neg_neg]

/-- Covariance of one bounded column under the two unitary actions. -/
structure Coaction (C : ColumnSystem F H) (U : ℝ → H →L[ℂ] H) (V : ℝ → F →L[ℂ] F) : Prop where
  outer : Flow U
  base : Flow V
  move : ∀ {A a}, C.pair A a → ∀ t, C.pair (U t ∘L A ∘L V (-t)) (U t a)

namespace Coaction
variable (h : Coaction C U V)
include h

theorem probe_value {z : F} {Y : H →L[ℂ] H}
    (hy : ∀ {A a}, C.pair A a → A z = Y a)
    {A : F →L[ℂ] H} {a : H} (ha : C.pair A a) (b : H) (t : ℝ) :
    ⟪z,V t (adjoint A b)⟫ = ⟪Y (U t a),U t b⟫ := by
  have he := hy (h.move ha t)
  let T : H →ₗᵢ[ℂ] H := ⟨(U t).toLinearMap, h.outer.norm t⟩
  rw [← h.base.adj, ContinuousLinearMap.adjoint_inner_right, ← he]
  exact (T.inner_map_map _ _).symm

variable [SeparableSpace H]

theorem filter_entry (sep : C.Separates) {S T D : Set ℝ}
    (hd : MeasurableSet D) (hs : ∀ x ∈ S, ∀ y ∈ T, y-x ∈ D)
    {k : ℝ → ℂ} (hk : Integrable k) {c : ℂ} (hc : ∀ x ∈ D, symbol k x = c)
    {A : F →L[ℂ] H} {a b : H} (ha : C.pair A a)
    (hu : ∀ y, (fun t ↦ ⟪y,U t a⟫) ∈ band S)
    (hv : ∀ y, (fun t ↦ ⟪y,U t b⟫) ∈ band T) :
    smooth V k (adjoint A b) = c • adjoint A b := by
  apply sep
  rintro z ⟨Y,hy⟩
  have he := mixed_filter (h.outer.cont a) (h.outer.cont b)
    (fun t ↦ (h.outer.norm t a).trans (h.outer.norm 0 a).symm)
    (fun t ↦ (h.outer.norm t b).trans (h.outer.norm 0 b).symm)
    hd hs hk hc hu hv Y
  simp only [smooth, ← integral_inner (h.base.integrable hk _), inner_smul_right,
    h.probe_value hy ha, he, h.outer.zero, one_apply_eq_self,
    ContinuousLinearMap.adjoint_inner_right, hy ha]

/-- The two crossed Gram matrices have disjoint spectra if their
difference bands are separated by a Fourier filter. -/
theorem crossed (sep : C.Separates) {S T D E : Set ℝ}
    (hd : MeasurableSet D) (hs : ∀ x ∈ S, ∀ y ∈ T, y-x ∈ D)
    (he : MeasurableSet E) (ht : ∀ x ∈ T, ∀ y ∈ S, y-x ∈ E)
    {k : ℝ → ℂ} (hk : Integrable k)
    (hone : ∀ x ∈ D, symbol k x = 1) (hzero : ∀ x ∈ E, symbol k x = 0)
    {ι : Type*} [Fintype ι] (q p : C.Row ι)
    (hu : ∀ i y, (fun t ↦ ⟪y,U t (q.a i)⟫) ∈ band S)
    (hv : ∀ i y, (fun t ↦ ⟪y,U t (p.a i)⟫) ∈ band T) :
    ⟪q.gram p,p.gram q⟫ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ _
  change ⟪adjoint (q.A i) (p.a j), adjoint (p.A i) (q.a j)⟫ = 0
  have h₁ := h.filter_entry sep hd hs hk hone (q.pair i) (hu i) (hv j)
  have h₂ := h.filter_entry sep he ht (reverse_integrable hk)
    (c := 0) (fun x hx ↦ by rw [reverse_symbol, hzero x hx, map_zero])
    (p.pair i) (hv i) (hu j)
  rw [one_smul] at h₁
  rw [← h₁, h.base.reverse_inner hk, h₂, zero_smul, inner_zero_right]

#print axioms crossed
end Coaction
end KiwiLean.R403.Cotlar
