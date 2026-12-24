import KiwiLean.R404.MultipointCauchyEstimate
import KiwiLean.R404.TriangularMultipointCircuitPower

/-! R404 §3: undo simultaneous literal point-arm conditioning at
the correct scale without paying the diverging small-scale reference
normalizer. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

namespace KiwiLean.R404.Triangular

def scaledCutoffMass {ι : Type*} [Fintype ι] (p : Set.Icc (0 : ℝ) 1) (R Kcut : ℝ)
    (x : ι → Site) : ℝ :=
  R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw p).real (euclideanJointCutoff R Kcut x)

def disjointArmNormalizer {ι : Type*} [Fintype ι] (p : Set.Icc (0 : ℝ) 1) (R b : ℝ)
    (x : ι → Site) (z : ι → PhysicalPlane) : ℝ :=
  R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw p).real (jointLocatedPointArms R x z b)

def criticalArmNormalizer (m : ℕ) (c b : ℝ) : ℝ :=
  (c/b^armExponent)^m

def relativeLocatedArmMass (p : Set.Icc (0 : ℝ) 1) (R b c : ℝ) (x : Site) (z : PhysicalPlane) : ℝ :=
  (b*R)^armExponent * (siteLaw p).real (locatedPointArm R x z b)/c

def armProductError (m : ℕ) (e : ℝ) : ℝ := ((2 : ℝ)^m-1)*e

theorem disjointArmNormalizer_eq_product {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R b c : ℝ} (hR : 0 < R) (hb : 0 < b) (hc : 0 < c)
    (x : ι → Site) (z : ι → PhysicalPlane)
    (hx : ∀ i, dist (scaledEquilateral R (x i)) (z i) < b)
    (hDis : Pairwise fun i j => (b+R⁻¹)+(b+R⁻¹) < dist (z i) (z j)) :
    disjointArmNormalizer p R b x z = criticalArmNormalizer (Fintype.card ι) c b *
      ∏ i, relativeLocatedArmMass p R b c (x i) (z i) := by
  unfold disjointArmNormalizer jointLocatedPointArms criticalArmNormalizer
  rw [measureReal_joint_locatedPointArms_eq_prod p hR x z hx hDis]
  rw [Real.rpow_mul hR.le,Real.rpow_natCast,← Finset.card_univ]
  rw [← Finset.prod_const (s := Finset.univ) (R^armExponent),
    ← Finset.prod_const (s := Finset.univ) (c/b^armExponent),← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold relativeLocatedArmMass
  rw [Real.mul_rpow hb.le hR.le]
  field_simp [hc.ne', (Real.rpow_pos_of_pos hb armExponent).ne']

theorem scaledCutoffMass_eq_conditioned {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R b Kcut : ℝ} (x : ι → Site) (z : ι → PhysicalPlane)
    (hFar : ∀ i, ∃ j, x j ∈ locatedExterior R (z i) b) :
    scaledCutoffMass p R Kcut x = disjointArmNormalizer p R b x z *
      ((siteLaw p)[|jointLocatedPointArms R x z b]).real (euclideanJointCutoff R Kcut x) := by
  let μ := siteLaw p
  let A := jointLocatedPointArms R x z b
  let H := euclideanJointCutoff R Kcut x
  have hs : A ∩ H = H := inter_eq_right.mpr (euclideanJointCutoff_subset_jointLocatedPointArms hFar)
  have he := cond_mul_eq_inter (measurableSet_jointLocatedPointArms R x z b) H μ
  change (μ[|A]) H * μ A = μ (A ∩ H) at he
  rw [hs] at he
  unfold scaledCutoffMass disjointArmNormalizer
  change _ * μ.real H = _ * μ.real A * (μ[|A]).real H
  simp only [measureReal_def]
  rw [← he,ENNReal.toReal_mul]
  ring

theorem disjointArmNormalizer_rel_error {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R b c e : ℝ} (hR : 0 < R) (hb : 0 < b) (hc : 0 < c)
    (x : ι → Site) (z : ι → PhysicalPlane)
    (hx : ∀ i, dist (scaledEquilateral R (x i)) (z i) < b)
    (hDis : Pairwise fun i j => (b+R⁻¹)+(b+R⁻¹) < dist (z i) (z j))
    (he : e ≤ 1) (hApprox : ∀ i, |relativeLocatedArmMass p R b c (x i) (z i)-1| ≤ e) :
    |disjointArmNormalizer p R b x z/criticalArmNormalizer (Fintype.card ι) c b-1| ≤
      armProductError (Fintype.card ι) e := by
  rw [disjointArmNormalizer_eq_product p hR hb hc x z hx hDis]
  have hm : 0 < criticalArmNormalizer (Fintype.card ι) c b := by
    exact pow_pos (div_pos hc (Real.rpow_pos_of_pos hb _)) _
  rw [mul_comm (criticalArmNormalizer _ _ _),mul_div_cancel_right₀ _ hm.ne']
  exact abs_prod_sub_one_le Finset.univ (fun i => relativeLocatedArmMass p R b c (x i) (z i))
    he (fun i _ => hApprox i)

theorem disjointArmNormalizer_approx {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R b c e Kcut M : ℝ} (hR : 0 < R) (hb : 0 < b) (hc : 0 < c)
    (x : ι → Site) (z : ι → PhysicalPlane)
    (hx : ∀ i, dist (scaledEquilateral R (x i)) (z i) < b)
    (hDis : Pairwise fun i j => (b+R⁻¹)+(b+R⁻¹) < dist (z i) (z j))
    (hFar : ∀ i, ∃ j, x j ∈ locatedExterior R (z i) b)
    (he : 0 ≤ e) (he₁ : e ≤ 1) (heSmall : armProductError (Fintype.card ι) e ≤ 1/2)
    (hApprox : ∀ i, |relativeLocatedArmMass p R b c (x i) (z i)-1| ≤ e)
    (hM : scaledCutoffMass p R Kcut x ≤ M) :
    |scaledCutoffMass p R Kcut x - criticalArmNormalizer (Fintype.card ι) c b *
      ((siteLaw p)[|jointLocatedPointArms R x z b]).real (euclideanJointCutoff R Kcut x)| ≤
      2*M*armProductError (Fintype.card ι) e := by
  have heq := scaledCutoffMass_eq_conditioned p (Kcut := Kcut) x z hFar
  rw [heq] at hM ⊢
  apply abs_sub_normalized_le _ measureReal_nonneg _ heSmall
    (disjointArmNormalizer_rel_error p hR hb hc x z hx hDis he₁ hApprox) hM
  · exact pow_pos (div_pos hc (Real.rpow_pos_of_pos hb _)) _
  · unfold armProductError
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) he

theorem locatedPointArm_ne_zero_of_relative_error {p : Set.Icc (0 : ℝ) 1} {R b c e : ℝ}
    {x : Site} {z : PhysicalPlane} (he : e < 1)
    (h : |relativeLocatedArmMass p R b c x z-1| ≤ e) :
    siteLaw p (locatedPointArm R x z b) ≠ 0 := by
  intro hz
  simp [relativeLocatedArmMass,Measure.real,hz] at h
  linarith only [h,he]

#print axioms disjointArmNormalizer_eq_product
#print axioms scaledCutoffMass_eq_conditioned
#print axioms disjointArmNormalizer_approx

end KiwiLean.R404.Triangular
