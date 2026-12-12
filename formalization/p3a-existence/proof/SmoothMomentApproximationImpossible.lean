import MomentContradictionCriterion
import DiscSignedFourierSlice
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators Classical

theorem smooth_slices_cannot_approximate_bounded_with_fixed_mass (c C M : ℝ)
    (hc : 0<c) (hC : 0≤C) (hM : 0≤M)
    (H : ∀ ε : ℝ, 0<ε → ∃ S : Finset ℕ, ∀ δ : ℝ, 0<δ → δ≤1 →
      ∃ (T : Finset ℕ) (a : ℕ→ℂ) (Y : C(AddCircle (1:ℝ),ℝ)),
      (∀ n∈T,0<n ∧ n.primeFactors⊆S) ∧
      (∀ u : Bool×T,‖signedSliceCoeff T a u‖≤δ) ∧
      c≤(∑ u : Bool×T,‖signedSliceCoeff T a u‖^2) ∧
      (∑ u : Bool×T,‖signedSliceCoeff T a u‖^2)≤M ∧
      (∀ t,|Y t|≤C) ∧
      (∫ t,|(finiteFourierValue (signedSliceFrequency T) (signedSliceCoeff T a) t).re - Y t|^2
        ∂haarAddCircle)≤ε) : False := by
  classical
  obtain ⟨k,hk⟩ := factorial_moment_barrier c C hc hC
  let q := k+2
  let P : ℝ := ((Fintype.card (Finset (Finset (Fin (2*q)⊕Fin (2*q)))) : ℕ):ℝ)*M^(2*q)
  let U := P+1
  have hU : 0≤U := by dsimp [U,P]; positivity
  let ε := 1/(U+1)
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨S,hS⟩ := H ε hε
  let D := (q.factorial:ℝ)*(q:ℝ)^2*M^(k+1)+smoothMomentErrorConstant S M q
  have hD : 0≤D := add_nonneg (by positivity) (smoothMomentErrorConstant_nonneg S M q hM)
  have hD' := smoothMomentErrorConstant_nonneg S M (2*q) hM
  obtain ⟨δ,hδ,hδ1,hδD,hδD'⟩ := small_error_parameter D _ hD hD'
  obtain ⟨T,a,Y,hT,ha,h_mass_lower,h_mass_upper,hY,hYZ⟩ := hS δ hδ hδ1
  have hTn : T.Nonempty := by
    by_contra! h
    rw [h] at h_mass_lower
    simp at h_mass_lower
    linarith
  let _ : Nonempty (Bool×T) := by
    obtain ⟨n,hn⟩ := hTn
    exact ⟨(true,⟨n,hn⟩)⟩
  let f := signedSliceFrequency T
  let g := signedSliceCoeff T a
  let Z (t : AddCircle (1:ℝ)) := (finiteFourierValue f g t).re
  let s := signedSliceFlip T
  let V := ∑ u : Bool×T,‖g u‖^2
  have hf := signedSliceFrequency_injective T (fun i hi => (hT i hi).1)
  have hfn (i : Bool×T) : f i≠0 := by
    obtain ⟨b,n⟩ := i
    have H := (hT n.val n.property).1
    cases b <;> simp [f,signedSliceFrequency,show n.val≠0 by omega]
  have hS' (i : Bool×T) : (f i).natAbs.primeFactors⊆S := by
    obtain ⟨b,n⟩ := i
    cases b <;> simpa [f,signedSliceFrequency] using (hT n.val n.property).2
  have hg (i : Bool×T) : g (s i)=star (g i) := signedSliceCoeff_flip T a i
  have hfs (i : Bool×T) : f (s i)=-f i := signedSliceFrequency_flip T i
  have hu := smooth_fourier_even_moment_upper (2*q) S f hf hfn hS' g s hfs hg M δ
    hM hδ.le hδ1 ha h_mass_upper
  have hl := smooth_fourier_even_moment_lower k S f hf hfn hS' g s hfs hg M δ
    hM hδ.le hδ1 ha h_mass_upper
  have hUpper : (∫ t,|Z t|^(2*(2*q)) ∂haarAddCircle)≤U :=
    hu.trans (add_le_add_right hδD' P)
  have hv : c≤V := h_mass_lower
  have hvM : V≤M := h_mass_upper
  have hnon : 0≤V := hc.le.trans hv
  have hLoss : (q.factorial:ℝ)*(((q:ℝ)^2*δ^2)*V^(k+1))
      +δ*smoothMomentErrorConstant S M q≤1 := by
    have hδ₂ : δ^2≤δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    have p : V^(k+1)≤M^(k+1) := pow_le_pow_left₀ hnon hvM _
    have H₁ := mul_le_mul hδ₂ p (pow_nonneg hnon _) hδ.le
    have H₂ := mul_le_mul_of_nonneg_left H₁ (show 0≤(q.factorial:ℝ)*(q:ℝ)^2 by positivity)
    dsimp only [D] at hδD
    nlinarith only [H₂,hδD]
  have hLead := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hv q)
    (show (0:ℝ)≤q.factorial by positivity)
  have hBase : (1:ℝ)≤(C+1)^(2*q) := one_le_pow₀ (n:=2*q) (by linarith only [hC] : (1:ℝ)≤C+1)
  have hx : (C+1)^(2*q)+1 < ∫ t,|Z t|^(2*q) ∂haarAddCircle := by
    change 3*(C+1)^(2*q)<(q.factorial:ℝ)*c^q at hk
    change (q.factorial:ℝ)*(V^q-(((q:ℝ)^2*δ^2)*V^(k+1)))-δ*smoothMomentErrorConstant S M q
        ≤ ∫ t,|Z t|^(2*q) ∂haarAddCircle at hl
    nlinarith only [hk,hLead,hLoss,hBase,hl]
  have hZ : Continuous Z := by
    dsimp [Z,finiteFourierValue]
    fun_prop
  have hP : Continuous (fun t => |Z t|^(2*q)) := hZ.abs.pow _
  have hDiff : Continuous (fun t => |Z t-Y t|) := (hZ.sub Y.continuous).abs
  exact high_moments_contradict_bounded_approximation haarAddCircle Y Z C U (2*q) hC hU
    (Filter.Eventually.of_forall hY) (hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hP.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hDiff.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hUpper hYZ hx

#print axioms smooth_slices_cannot_approximate_bounded_with_fixed_mass
end KiwiLean.P3a
