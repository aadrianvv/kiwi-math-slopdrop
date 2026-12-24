import KiwiLean.R404.TriangularMultipointCircuitError

/-! R404 PROOF §3: explicit choice and count of the actual annular
trials in the first H-to-H_δ approximation. The certified relative
error is a genuine power of δ/b after the integer floors and the
equilateral geometry. This is not the later coupling between point
and annular-source conditionings. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

private theorem euclideanRadius_le_two_siteRadius (x : Site) :
    euclideanRadius x ≤ 2*(siteRadius x:ℝ) := by
  let a := (x.1:ℝ)
  let b := (x.2:ℝ)
  let m := (siteRadius x:ℝ)
  have hc (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun q : ℤ => (q:ℝ)) (Int.natCast_natAbs z)
  have ha : |a| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_left x.1.natAbs x.2.natAbs)
  have hb : |b| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_right x.1.natAbs x.2.natAbs)
  have hm : 0 ≤ m := by positivity
  have h₁ := (sq_le_sq₀ (abs_nonneg a) hm).2 ha
  have h₂ := (sq_le_sq₀ (abs_nonneg b) hm).2 hb
  rw [sq_abs] at h₁ h₂
  have h₃ : a*b ≤ m*m := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hm)
  have hs : euclideanRadius x^2 = a^2+a*b+b^2 := euclideanRadius_sq x
  change euclideanRadius x ≤ 2*m
  exact (sq_le_sq₀ (show 0 ≤ euclideanRadius x from norm_nonneg _) (by positivity)).mp
    (by nlinarith [sq_nonneg m])

def cutoffTrialBase (R δ : ℝ) : ℕ := ⌈24*R*δ⌉₊

def cutoffTrialCount (δ b : ℝ) : ℕ := ⌊Real.log (b/(200*δ))/Real.log 4⌋₊

def cutoffReplacementPower (q : ℝ) : ℝ := -Real.log (1-q)/Real.log 4

theorem cutoffReplacementPower_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    0 < cutoffReplacementPower q := by
  unfold cutoffReplacementPower
  exact div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) (Real.log_pos (by norm_num))

private theorem cutoffTrialCount_pow_le {δ b : ℝ} (hδ : 0 < δ) (hB : 200*δ ≤ b) :
    (4 : ℝ)^(cutoffTrialCount δ b) ≤ b/(200*δ) := by
  let X := b/(200*δ)
  have hX : 1 ≤ X := (le_div_iff₀ (by positivity : 0 < 200*δ)).mpr (by simpa using hB)
  have hL : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (4 : ℝ)^(Real.log X/Real.log 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (div_nonneg (Real.log_nonneg hX) hL.le))
    _ = _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [show Real.log 4*(Real.log X/Real.log 4) = Real.log X by field_simp [hL.ne']]
      exact Real.exp_log (zero_lt_one.trans_le hX)

theorem cutoffTrialCount_failure_power {δ b q : ℝ} (hδ : 0 < δ) (hB : 200*δ ≤ b)
    (hq : 0 < q) (hq₁ : q < 1) :
    (1-q)^(cutoffTrialCount δ b) ≤ (1-q)⁻¹ * (200*δ/b)^cutoffReplacementPower q := by
  let X := b/(200*δ)
  let Q : ℝ := 1-q
  let t := Real.log X/Real.log 4
  have hb : 0 < b := (show 0 < 200*δ by positivity).trans_le hB
  have hX : 0 < X := by dsimp [X]; positivity
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hQ₁ : Q ≤ 1 := by dsimp [Q]; linarith
  have hf : t-1 ≤ (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have hInv : 200*δ/b = X⁻¹ := by dsimp [X]; rw [inv_div]
  change Q^⌊t⌋₊ ≤ Q⁻¹ * _
  rw [← Real.rpow_natCast]
  calc
    _ ≤ Q^(t-1) := Real.rpow_le_rpow_of_exponent_ge hQ hQ₁ hf
    _ = Q⁻¹ * Q^t := by rw [Real.rpow_sub hQ,Real.rpow_one,div_eq_mul_inv,mul_comm]
    _ = _ := by
      rw [hInv]
      congr 1
      rw [Real.rpow_def_of_pos hQ,Real.rpow_def_of_pos (inv_pos.mpr hX),Real.log_inv]
      congr 1
      dsimp [t,cutoffReplacementPower,Q]
      ring

private theorem locatedDisk_subset_cutoffInnerBox {R δ : ℝ} (hR : 0 < R) (hRD : 1 ≤ R*δ)
    {x : Site} {z : PhysicalPlane} (hx : x ∈ locatedDisk R z δ) :
    locatedDisk R z δ ⊆ boxAround x (cutoffTrialBase R δ / 4) := by
  intro y hy
  have hT := dist_triangle (scaledEquilateral R y) z (scaledEquilateral R x)
  rw [dist_comm z (scaledEquilateral R x),dist_scaledEquilateral_eq hR] at hT
  have hY : dist (scaledEquilateral R y) z ≤ δ := hy
  have hX : dist (scaledEquilateral R x) z ≤ δ := hx
  have hU : euclideanRadius (y-x)/R ≤ 2*δ := by linarith only [hT,hY,hX]
  have hEu := (div_le_iff₀ hR).mp hU
  have hm := latticeRadius_le_twice_euclidean (y-x)
  let t := cutoffTrialBase R δ
  have ht₀ : 24*R*δ ≤ (t : ℝ) := Nat.le_ceil _
  have ht₁ : (t : ℝ) ≤ 4*((t/4 : ℕ) : ℝ)+3 := by
    exact_mod_cast (show t ≤ 4*(t/4)+3 by omega)
  have hy' : (siteRadius (y-x) : ℝ) ≤ ((t/4 : ℕ) : ℝ) := by
    nlinarith only [ht₀,ht₁,hm,hEu,hRD]
  change siteRadius (y-x) ≤ t/4
  exact_mod_cast hy'

private theorem cutoffOuterBox_subset_locatedDisk {R δ b : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hRD : 1 ≤ R*δ) (hB : 200*δ ≤ b) {x : Site} {z : PhysicalPlane} (hx : x ∈ locatedDisk R z δ) :
    boxAround x (annularTrialScale (cutoffTrialBase R δ) (cutoffTrialCount δ b)) ⊆ locatedDisk R z (b/2) := by
  intro y hy
  have hbase : (cutoffTrialBase R δ : ℝ) ≤ 25*R*δ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 24*R*δ by positivity)
    change (cutoffTrialBase R δ : ℝ) < 24*R*δ+1 at h
    linarith only [h,hRD]
  have hN := cutoffTrialCount_pow_le hδ hB
  have hOut : (annularTrialScale (cutoffTrialBase R δ) (cutoffTrialCount δ b) : ℝ) ≤ b*R/8 := by
    unfold annularTrialScale
    push_cast
    calc
      _ ≤ (25*R*δ)*(b/(200*δ)) := mul_le_mul hbase hN (by positivity) (by positivity)
      _ = _ := by field_simp [hδ.ne']; ring
  have hY : ((siteRadius (y-x) : ℕ) : ℝ) ≤ b*R/8 := by
    exact (by exact_mod_cast (show siteRadius (y-x) ≤ _ from hy) :
      (siteRadius (y-x) : ℝ) ≤ (annularTrialScale (cutoffTrialBase R δ) (cutoffTrialCount δ b) : ℝ)).trans hOut
  have hEu := euclideanRadius_le_two_siteRadius (y-x)
  have hD : dist (scaledEquilateral R y) (scaledEquilateral R x) ≤ b/4 := by
    rw [dist_scaledEquilateral_eq hR,div_le_iff₀ hR]
    linarith only [hY,hEu]
  have hT := dist_triangle (scaledEquilateral R y) (scaledEquilateral R x) z
  change dist (scaledEquilateral R y) z ≤ b/2
  have hx' : dist (scaledEquilateral R x) z ≤ δ := hx
  linarith only [hT,hD,hx',hB,hδ]

/-- First quantitative §3 replacement, in the actual conditional law
of all disjoint marked microscopic arm tests. The RSW hypothesis is
only the unconditioned ordinary open-surrounding-circuit bound over
the displayed scale range. -/
theorem conditional_jointCutoff_compare_proxy_power {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R δ b K : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hRD : 1 ≤ R*δ)
    (hB : 200*δ ≤ b) (hK : b/2 < K)
    (x : ι → Site) (z : ι → PhysicalPlane) (o : ι) (h0 : x o = 0) (hz0 : z o = 0)
    (hCenters : ∀ i, x i ∈ locatedDisk R (z i) δ)
    (hDis : Pairwise fun i j => b < dist (z i) (z j))
    (hMass : 0 < (siteLaw p).real (jointLocatedPointArms R x z b))
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hRSW : ∀ (i : ι) (t : ℕ), 20 ≤ t → (t : ℝ) ≤ b*R/8 →
      q ≤ (siteLaw p).real (openSurroundingCircuit (x i) t)) :
    let μ := (siteLaw p)[|jointLocatedPointArms R x z b]
    |μ.real (euclideanJointCutoff R K x) - μ.real (euclideanProxyEvent R δ K z o)| ≤
      (Fintype.card ι : ℝ) * ((1-q)⁻¹ * (200*δ/b)^cutoffReplacementPower q) := by
  let t := cutoffTrialBase R δ
  let n := cutoffTrialCount δ b
  let μ := siteLaw p
  let A := jointLocatedPointArms R x z b
  let H := euclideanJointCutoff R K x
  let P := euclideanProxyEvent R δ K z o
  have ht₀ : 24*R*δ ≤ (t : ℝ) := Nat.le_ceil _
  have ht : 20 ≤ t := by exact_mod_cast (show (20 : ℝ) ≤ (t : ℝ) by nlinarith only [ht₀,hRD])
  have hb : 0 < b := (show 0 < 200*δ by positivity).trans_le hB
  have hBase : (t : ℝ) ≤ 25*R*δ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 24*R*δ by positivity)
    change (t : ℝ) < 24*R*δ+1 at h
    linarith only [h,hRD]
  have hPow := cutoffTrialCount_pow_le hδ hB
  have hScale : (annularTrialScale t n : ℝ) ≤ b*R/8 := by
    unfold annularTrialScale
    push_cast
    calc
      _ ≤ (25*R*δ)*(b/(200*δ)) := mul_le_mul hBase hPow (by positivity) (by positivity)
      _ = _ := by field_simp [hδ.ne']; ring
  have hRSW' (i : ι) (k : Fin n) :
      q ≤ μ.real (openSurroundingCircuit (x i) (annularTrialScale t k.val)) := by
    have hk₁ : t ≤ annularTrialScale t k.val := by
      simpa only [annularTrialScale,pow_zero,mul_one] using annularTrialScale_mono t (Nat.zero_le k.val)
    have hk₂ : annularTrialScale t k.val ≤ annularTrialScale t n := annularTrialScale_mono t k.isLt.le
    exact hRSW i _ (ht.trans hk₁) ((by exact_mod_cast hk₂ : (annularTrialScale t k.val : ℝ) ≤
      (annularTrialScale t n : ℝ)).trans hScale)
  have hBound (i : ι) : boxAround (x i) (annularTrialScale t n) ⊆ locatedDisk R (z i) (b/2) :=
    cutoffOuterBox_subset_locatedDisk hR hδ hRD hB (hCenters i)
  have hDis' : Pairwise fun i j => Disjoint (boxAround (x i) (annularTrialScale t n))
      (boxAround (x j) (annularTrialScale t n)) :=
    fun i j hij => (locatedDisk_disjoint (show b/2+b/2 < dist (z i) (z j) by
      linarith only [hDis hij])).mono (hBound i) (hBound j)
  have hErr :=
    measureReal_jointCutoff_compare_proxy_on_arms p hR x z o h0 hz0 ht
      (show b/2 < b by linarith only [hb]) hK (show δ < b by linarith only [hB,hδ]) hCenters
      (fun i => locatedDisk_subset_cutoffInnerBox hR hRD (hCenters i)) hBound hDis' hq₁.le hRSW'
  have hAm : MeasurableSet A := measurableSet_jointLocatedPointArms R x z b
  have hCond (B : Set Config) : (μ[|A]).real B = μ.real (B∩A)/μ.real A := by
    simp only [measureReal_def,cond_apply hAm,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul,inter_comm]
  change |(μ[|A]).real H - (μ[|A]).real P| ≤ _
  rw [hCond,hCond,← sub_div,abs_div,abs_of_pos hMass]
  calc
    _ ≤ (Fintype.card ι : ℝ)*(1-q)^n := (div_le_iff₀ hMass).mpr (by
      change |μ.real (H∩A)-μ.real (P∩A)| ≤ _
      convert hErr using 1
      ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (cutoffTrialCount_failure_power hδ hB hq hq₁) (by positivity)

#print axioms cutoffTrialCount_failure_power
#print axioms conditional_jointCutoff_compare_proxy_power

end KiwiLean.R404.Triangular
