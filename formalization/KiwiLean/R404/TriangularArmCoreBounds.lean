import KiwiLean.R404.TriangularArmProbabilityBounds
import KiwiLean.R404.TriangularReservoirModerate

/-! R404: derive the first and second core-arm count moments in
FISHER (5) from ordinary one-arm lower and upper estimates. The
two-arm input is no longer assumed; disjoint boxes and exact layer
sizes yield the bound in triangular lattice coordinates. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem card_reservoirCore (center : Site) (t : ℕ) :
    (reservoirCore center t).card = (2*(t/20)+1)^2 := by
  exact (Set.ncard_eq_toFinset_card _ (finite_boxAround center (t/20))).symm.trans
    (ncard_boxAround center (t/20))

theorem reservoirCore_card_lower (center : Site) (t : ℕ) :
    ((t : ℝ)/20)^2 ≤ ((reservoirCore center t).card : ℝ) := by
  rw [card_reservoirCore]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
  exact_mod_cast (show t ≤ (2*(t/20)+1)*20 by omega)

theorem reservoirCore_card_upper (center : Site) {t : ℕ} (ht : 1 ≤ t) :
    ((reservoirCore center t).card : ℝ) ≤ 9 * (t : ℝ)^2 := by
  have hn : (2*(t/20)+1 : ℕ) ≤ 3*t := by omega
  calc
    _ = ((2*(t/20 : ℕ) : ℕ) + 1 : ℝ)^2 := by rw [card_reservoirCore]; push_cast; ring
    _ ≤ (3*(t : ℝ))^2 := by exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
    _ = _ := by ring

theorem latticeDist_le_of_mem_reservoirCore {x y center : Site} {t : ℕ}
    (hx : x ∈ reservoirCore center t) (hy : y ∈ reservoirCore center t) :
    latticeDist x y ≤ t := by
  have h₁ := mem_reservoirCore.mp hx
  have h₂ := mem_reservoirCore.mp hy
  have hh := latticeDist_triangle x center y
  rw [latticeDist_comm x center] at hh
  omega

def coreFirstConstant (k : ℝ) : ℝ := k*(3 : ℝ)^(-armExponent)/400

def coreSecondConstant (K : ℝ) : ℝ :=
  72 * (2 : ℝ) ^ (2-2*armExponent) * armPairConstant K

theorem coreFirstConstant_pos {k : ℝ} (hk : 0 < k) : 0 < coreFirstConstant k := by
  unfold coreFirstConstant
  positivity

theorem coreSecondConstant_pos (K : ℝ) : 0 < coreSecondConstant K := by
  unfold coreSecondConstant
  have h := armPairConstant_pos K
  positivity

theorem integral_reservoirCore_armCount_lower
    (p : Set.Icc (0 : ℝ) 1) (center : Site) {t : ℕ} (ht : 0 < t) {k : ℝ} (hk : 0 ≤ k)
    (harm : ∀ x ∈ reservoirCore center t, k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
      (siteLaw p).real (fullPlaneArm x (3*t))) :
    coreFirstConstant k * (t : ℝ)^volumeExponent ≤
      ∫ ω, (fullPlaneArmCount (reservoirCore center t) (3*t) ω : ℝ) ∂siteLaw p := by
  let A := reservoirCore center t
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  rw [integral_fullPlaneArmCount]
  calc
    _ = ((t : ℝ)/20)^2 * (k * ((3*t : ℕ) : ℝ)^(-armExponent)) := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) ht'.le, div_pow]
      have he : (t : ℝ)^2 * (t : ℝ)^(-armExponent) = (t : ℝ)^volumeExponent := by
        rw [← Real.rpow_two (t : ℝ), ← Real.rpow_add ht']
        norm_num [armExponent, volumeExponent]
      unfold coreFirstConstant
      rw [← he]
      ring
    _ ≤ (A.card : ℝ) * (k * ((3*t : ℕ) : ℝ)^(-armExponent)) :=
      mul_le_mul_of_nonneg_right (reservoirCore_card_lower center t) (by positivity)
    _ = ∑ _x ∈ A, k * ((3*t : ℕ) : ℝ)^(-armExponent) := by simp
    _ ≤ _ := Finset.sum_le_sum harm

theorem integral_reservoirCore_armCount_sq_upper
    (p : Set.Icc (0 : ℝ) 1) (center : Site) {t : ℕ} (ht : 0 < t) {K : ℝ} (hK : 0 ≤ K)
    (harm : ∀ (x : Site) (L : ℕ), 0 < L → L ≤ 3*t →
      (siteLaw p).real (fullPlaneArm x L) ≤ K * (L : ℝ)^(-armExponent)) :
    (∫ ω, (fullPlaneArmCount (reservoirCore center t) (3*t) ω : ℝ)^2 ∂siteLaw p) ≤
      coreSecondConstant K * ((t : ℝ)^volumeExponent)^2 := by
  let A := reservoirCore center t
  let C := armPairConstant K
  have hC : 0 < C := armPairConstant_pos K
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have htwo : (t : ℝ)+1 ≤ 2*(t : ℝ) := by
    have h₁ : (1 : ℝ) ≤ t := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ht.ne')
    linarith
  have hinner (x : Site) (hx : x ∈ A) :
      (∑ y ∈ A, (siteLaw p).real (fullPlaneArm x (3*t) ∩ fullPlaneArm y (3*t))) ≤
        C * (8 * ((t : ℝ)+1) ^ (2-2*armExponent)) := by
    calc
      _ ≤ ∑ y ∈ A, C * (1+(latticeDist x y : ℝ)) ^ (-(2*armExponent)) := by
        apply Finset.sum_le_sum
        intro y hy
        have hdist := latticeDist_le_of_mem_reservoirCore hx hy
        exact fullPlaneArm_pair_decay p hK x y (3*t) (by omega) harm
      _ = C * ∑ y ∈ A, (1+(latticeDist x y : ℝ)) ^ (-(2*armExponent)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (lattice_decay_sum_le A x t (fun y hy => latticeDist_le_of_mem_reservoirCore hx hy)) hC.le
  rw [integral_fullPlaneArmCount_sq]
  calc
    _ ≤ ∑ _x ∈ A, C * (8 * ((t : ℝ)+1) ^ (2-2*armExponent)) := Finset.sum_le_sum hinner
    _ = (A.card : ℝ) * (C * (8 * ((t : ℝ)+1) ^ (2-2*armExponent))) := by simp
    _ ≤ (9*(t : ℝ)^2) * (C * (8 * ((2*(t : ℝ)) ^ (2-2*armExponent)))) := by
      refine mul_le_mul (reservoirCore_card_upper center ht) ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) htwo (by norm_num [armExponent])) (by norm_num)) hC.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht'.le]
      have he : (t : ℝ)^2 * (t : ℝ)^(2-2*armExponent) = ((t : ℝ)^volumeExponent)^2 := by
        rw [← Real.rpow_two (t : ℝ), ← Real.rpow_add ht']
        conv_rhs => rw [pow_two, ← Real.rpow_add ht']
        congr 1
        norm_num [armExponent,volumeExponent]
      unfold coreSecondConstant C
      rw [← he]
      ring

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

/-- FISHER (5) from the actual monotone central coupling geometry and
ordinary one-arm estimates alone. No two-point estimate, arm-count
moment bound, wired gain event or phase estimate is passed in. -/
theorem wiredMassLaw_phaseCoupling_of_oneArm
    {i : ι} {t : ℕ} (ht : 20 ≤ t) (center : Site) (p : Set.Icc (0 : ℝ) 1)
    (hInterior : G.interior i ⊆ boxAround center t)
    (hCore : boxAround center (t/20) ⊆ G.interior i)
    (hBoundary : ∀ b ∈ G.boundary i, t/2 ≤ latticeDist center b)
    (γ : Measure ((G.interior i → Bool) × (G.interior i → Bool))) [IsProbabilityMeasure γ]
    (hfirst : Measure.map Prod.fst γ = G.interiorLaw i p)
    {C : ℝ} (hsecond : Measure.map Prod.snd γ ≤ ENNReal.ofReal C • G.interiorLaw i p)
    (hag : ∀ᵐ w ∂γ, ∀ a : G.interior i, a.val ∉ boxAround center (t/4) → w.1 a = w.2 a)
    (hmon : ∀ᵐ w ∂γ, ∀ a, w.2 a = true → w.1 a = true)
    (hshield : ∀ᵐ w ∂γ, G.ClosedShield i w.2 (reservoirCore center t))
    {K k : ℝ} (hK : 0 ≤ K) (hk : 0 < k)
    (harmUpper : ∀ (x : Site) (L : ℕ), 0 < L → L ≤ 3*t →
      (siteLaw p).real (fullPlaneArm x L) ≤ K * (L : ℝ)^(-armExponent))
    (harmLower : ∀ x ∈ reservoirCore center t, k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
      (siteLaw p).real (fullPlaneArm x (3*t)))
    {θ b : ℝ}
    (hθlo : b ≤ |θ| * ((coreFirstConstant k/2) * (t : ℝ)^volumeExponent))
    (hθhi : |θ| *
      (resamplingUpperConstant K (coreFirstConstant k) (coreSecondConstant K) *
        (t : ℝ)^volumeExponent) ≤ Real.pi) :
    PhaseCouplingCertificate (G.wiredMassLaw i p) θ b C
      (resamplingSuccess (coreFirstConstant k) (coreSecondConstant K) / 2) := by
  have ht' : 0 < t := by omega
  exact G.wiredMassLaw_phaseCoupling_of_resampling ht center p hInterior hCore hBoundary γ hfirst hsecond
    hag hmon hshield hK (coreFirstConstant_pos hk) (coreSecondConstant_pos K)
    (fun x _ => harmUpper x (t/10) (by omega) (by omega))
    (integral_reservoirCore_armCount_lower p center ht' hk.le harmLower)
    (integral_reservoirCore_armCount_sq_upper p center ht' hK harmUpper) hθlo hθhi

#print axioms integral_reservoirCore_armCount_lower
#print axioms integral_reservoirCore_armCount_sq_upper
#print axioms wiredMassLaw_phaseCoupling_of_oneArm

end ReservoirGeometry
end KiwiLean.R404.Triangular
