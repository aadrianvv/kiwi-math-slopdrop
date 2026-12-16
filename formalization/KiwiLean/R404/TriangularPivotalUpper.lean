import KiwiLean.R404.TriangularPivotalBulkUpper
import KiwiLean.R404.TriangularPivotalOuterUpper

/-! # The finite circular Russo estimate with the stated arm inputs

No pivotal-geometry or shell-sum hypothesis remains. The literal
near-critical arm probability bounds are supplied separately.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open Set Filter Real MeasureTheory
open scoped BigOperators ENNReal Classical
noncomputable section

def pointwiseConstant (K : ℝ) : ℝ :=
  bulkLargeConstant K+bulkSmallConstant K+outerLargeConstant K+outerSmallConstant K

def pivotalSumConstant (K : ℝ) : ℝ := pointwiseConstant K*(bulkSumConstant+outerSumConstant)

theorem pivotalSumConstant_nonneg {K : ℝ} (h : 0≤K) : 0≤pivotalSumConstant K := by
  unfold pivotalSumConstant pointwiseConstant bulkLargeConstant bulkSmallConstant
    outerLargeConstant outerSmallConstant bulkSumConstant outerSumConstant
  have cfg : 0≤dyadicCountConstant (5/4) 2 := (dyadicCountConstant_pos (a:=5/4) (b:=2) (by norm_num)).le
  have e : 0≤dyadicCountConstant (15/16) 1 := (dyadicCountConstant_pos (a:=15/16) (b:=1) (by norm_num)).le
  positivity

theorem ArmPower.pointwise {p : Set.Icc (0:ℝ) 1} {r K : ℝ} (H : ArmPower p r K)
    (hr : 65536≤r) {x : Site} (hx : x∈euclideanRussoDisk r) :
    pivotalProb p r x≤pointwiseConstant K*(r^(-armExponent)*(bulkDistance x)^(-(5/4:ℝ)) +
      r^(-armExponent-5/16)*(cutoffDepth r x)^(-(15/16:ℝ))) := by
  let I := r^(-armExponent)*(bulkDistance x)^(-(5/4:ℝ))
  let O := r^(-armExponent-5/16)*(cutoffDepth r x)^(-(15/16:ℝ))
  let C := pointwiseConstant K
  have r0 : 0<r := by linarith only [hr]
  have K0 : 0≤K := zero_le_one.trans H.scale
  have I0 : 0≤I := by unfold I bulkDistance; positivity
  have O0 : 0≤O := by
    have d : 0≤cutoffDepth r x := zero_le_one.trans (le_max_left _ _)
    unfold O
    positivity
  have c1 : 0≤bulkLargeConstant K := by unfold bulkLargeConstant; positivity
  have c2 : 0≤bulkSmallConstant K := by unfold bulkSmallConstant; positivity
  have c3 : 0≤outerLargeConstant K := by unfold outerLargeConstant; positivity
  have c4 : 0≤outerSmallConstant K := by unfold outerSmallConstant; positivity
  have C0 : 0≤C := by change 0≤bulkLargeConstant K+bulkSmallConstant K+outerLargeConstant K+outerSmallConstant K; positivity
  have ib {c : ℝ} (hc : c≤C) (h : pivotalProb p r x≤c*I) :
      pivotalProb p r x ≤ C*(I+O) :=
    h.trans ((mul_le_mul_of_nonneg_right hc I0).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right O0) C0))
  have ob {c : ℝ} (hc : c≤C) (h : pivotalProb p r x≤c*O) :
      pivotalProb p r x ≤ C*(I+O) :=
    h.trans ((mul_le_mul_of_nonneg_right hc O0).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left I0) C0))
  by_cases bulk : (latticeDist 0 x:ℝ)≤r/64
  · by_cases small : 32≤latticeDist 0 x
    · exact ib (c:=bulkLargeConstant K) (by unfold C pointwiseConstant;linarith only [c2,c3,c4])
        (by simpa only [I,mul_assoc] using H.bulk_large hr x small bulk)
    · exact ib (c:=bulkSmallConstant K) (by unfold C pointwiseConstant;linarith only [c1,c3,c4])
        (by simpa only [I,mul_assoc] using H.bulk_small hr x (lt_of_not_ge small))
  · by_cases deep : 4096≤cutoffDepth r x
    · exact ob (c:=outerLargeConstant K) (by unfold C pointwiseConstant;linarith only [c1,c2,c4])
        (by simpa only [O,mul_assoc] using H.outer_large hr hx (lt_of_not_ge bulk) deep)
    · exact ob (c:=outerSmallConstant K) (by unfold C pointwiseConstant;linarith only [c1,c2,c3])
        (by simpa only [O,mul_assoc] using H.outer_small hr hx (lt_of_not_ge bulk) (lt_of_not_ge deep))

theorem ArmPower.pivotal_sum {p : Set.Icc (0:ℝ) 1} {r K : ℝ} (H : ArmPower p r K)
    (hr : 65536≤r) :
    let : Fintype (euclideanRussoDisk r) := (finite_euclideanDisk (r+1)).fintype
    (∑ i : euclideanRussoDisk r, (colorsOnLaw (euclideanRussoDisk r) p).real
      (KiwiLean.R404.pivotal (euclideanRussoEvent r) i)) ≤
      pivotalSumConstant K * r^(3/4-armExponent) := by
  let : Fintype (euclideanRussoDisk r) := (finite_euclideanDisk (r+1)).fintype
  let A := (finite_euclideanDisk (r+1)).toFinset
  have hA (x : Site) : x∈A ↔ x∈euclideanRussoDisk r := Set.Finite.mem_toFinset _
  have K0 : 0≤K := zero_le_one.trans H.scale
  have C0 : 0≤pointwiseConstant K := by
    unfold pointwiseConstant bulkLargeConstant bulkSmallConstant outerLargeConstant outerSmallConstant
    positivity
  have hsum := sum_from_shell_pointwise (r:=r) (A:=A) (K:=pointwiseConstant K)
    (by linarith only [hr]) C0 (fun x hx => (hA x).mp hx) (pivotalProb p r)
    (fun x h => H.pointwise hr ((hA x).mp h))
  rw [Finset.sum_subtype A hA] at hsum
  simpa only [pivotalProb,measureReal_pivot_eq_finite p (by linarith only [hr] : 0<r),
    pivotalSumConstant] using hsum

theorem microscopicArm_from_near_critical_inputs {c η b Λ K : ℝ}
    (disk : KiwiLean.R398.Arm.DiskPrefactor c η) (hb : 0<b) (hK : 0≤K)
    (p : ℝ → Set.Icc (0:ℝ) 1)
    (hparam : ∀ᶠ R in atTop,
      |(p R:ℝ)-(KiwiLean.R398.Arm.critical:ℝ)| ≤ Λ*R^(-(3/4:ℝ)))
    (arms : ∀ᶠ R in atTop, ∀ q : Set.Icc (0:ℝ) 1,
      (q:ℝ)∈Ioo (min (KiwiLean.R398.Arm.critical:ℝ) (p R:ℝ))
        (max (KiwiLean.R398.Arm.critical:ℝ) (p R:ℝ)) → ArmPower q (b*R) K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ R in atTop,
      |(b*R)^armExponent*euclideanArmProb (p R) (b*R)-c| ≤
        (Λ*pivotalSumConstant K)*b^(3/4:ℝ)+C*(b*R)^(-η) := by
  apply microscopicArm_from_pivotal_geometry disk hb (pivotalSumConstant_nonneg hK) p hparam
  filter_upwards [arms,eventually_ge_atTop (65536/b)] with R h Rge
  intro q hq
  have H := h q hq
  exact H.pivotal_sum (by nlinarith only [(div_le_iff₀ hb).mp Rge])

#print axioms ArmPower.pivotal_sum
#print axioms microscopicArm_from_near_critical_inputs

end
end KiwiLean.R404.Triangular.Pivotal

