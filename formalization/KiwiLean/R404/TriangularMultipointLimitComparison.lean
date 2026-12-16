import KiwiLean.R404.TriangularMultipointLimitInputs

/-! R404: quantitative two replacements on fixed good radii, and the
normalized stability estimate for the actual literal cutoff probability. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

namespace KiwiLean.R404.Triangular

def firstDiskReplacementError (m : ℕ) (q b δ : ℝ) : ℝ :=
  (m : ℝ)*((1-q)⁻¹*(200*δ/b)^cutoffReplacementPower q)

def secondDiskReplacementError (m : ℕ) (q Karm : ℝ≥0) (δ ν : ℝ) : ℝ :=
  (m : ℝ)*((1-insideOutGain q q Karm)⁻¹*(136*ν/δ)^insideOutErrorExponent q Karm)

theorem eventual_multipoint_cutoff_replacements {ι σ : Type*} [Fintype ι] [Nontrivial ι]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    {b₀ b δ ν Kcut c C : ℝ} {q Karm : ℝ≥0}
    (hν : 0 < ν) (hνδ : 136*ν ≤ δ) (hδb : 200*δ ≤ b) (hbb : b < b₀)
    (hz0 : z o = 0) (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ Karm)
    (he : C*b^(3/4 : ℝ) < 1)
    (microscopic : LocatedMicroscopicArmBound f b₀ c C)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm) (j : σ) :
    ∀ᶠ R in atTop,
      let μ := siteLaw ((f j).p R)
      let x := (f j).points R
      let H := euclideanJointCutoff R Kcut x
      let A := jointLocatedPointArms R x z b
      let P := euclideanProxyEvent R δ Kcut z o
      let B := jointLocatedDiskArms R ν b z
      |(μ[|A]).real H - (μ[|A]).real P| ≤ firstDiskReplacementError (Fintype.card ι) (q : ℝ) b δ ∧
        |(μ[|A]).real P - (μ[|B]).real P| ≤ secondDiskReplacementError (Fintype.card ι) q Karm δ ν := by
  have hδ : 0 < δ := by linarith only [hν,hνδ]
  have hb : 0 < b := by linarith only [hδ,hδb]
  have hνb : ν < b := by linarith only [hν,hνδ,hδb]
  have hδb' : δ < b := by linarith only [hδ,hδb]
  have hCut : b/2 < Kcut := by
    have H := hFar o
    rw [hz0,dist_self] at H
    linarith only [H,hbb,hb]
  have hFar' : ∀ i, dist (z i) 0+δ < Kcut := fun i => by linarith only [hFar i,hδb',hbb]
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hQ₁ : (q : ℝ) < 1 := by exact_mod_cast hq₁
  have hRν : ∀ᶠ R in atTop, 1 ≤ R*ν := by
    have ht : Tendsto (fun R : ℝ => ν*R) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hν).mpr tendsto_id
    simpa only [mul_comm] using ht.eventually_ge_atTop (1 : ℝ)
  filter_upwards [eventual_multipoint_arm_geometry (f j) hν hνb hbb hSep, hRν,
    microscopic j b hb hbb,ordinary.circuit j b hb hbb,ordinary.armRatio j b δ ν hν hνδ hδb hbb]
    with R ⟨hR,hLocate,hDis,_⟩ hRN hMic hCircuit hRatio
  let p := (f j).p R
  let x := (f j).points R
  have hCenters (i : ι) : x i ∈ locatedDisk R (z i) ν := hLocate i
  have hCenters' (i : ι) : x i ∈ locatedDisk R (z i) δ :=
    (hLocate i).trans (show ν ≤ δ by linarith only [hνδ,hν])
  have hDis' : Pairwise fun i j => b < dist (z i) (z j) :=
    fun _ _ hij => (show b ≤ 4*b₀ by linarith only [hbb,hb]).trans_lt (hSep hij)
  have hRδ : 1 ≤ R*δ :=
    hRN.trans (mul_le_mul_of_nonneg_left (show ν ≤ δ by linarith only [hνδ,hν]) hR.le)
  have hPos (i : ι) : siteLaw p (locatedPointArm R (x i) (z i) b) ≠ 0 :=
    locatedPointArm_ne_zero_of_relative_error he (hMic i)
  have hMass : 0 < (siteLaw p).real (jointLocatedPointArms R x z b) := by
    unfold jointLocatedPointArms
    rw [measureReal_joint_locatedPointArms_eq_prod p hR x z (fun i => (hLocate i).trans_lt hνb) hDis]
    exact Finset.prod_pos fun i _ => ENNReal.toReal_pos (hPos i) (measure_ne_top (siteLaw p) _)
  have hRsw₁ (i : ι) (t : ℕ) (ht : 20 ≤ t) (hTb : (t : ℝ) ≤ b*R/8) :
      (q : ℝ) ≤ (siteLaw p).real (openSurroundingCircuit (x i) t) := by
    exact ENNReal.toReal_mono (measure_ne_top (siteLaw p) _) (hCircuit i t ht hTb)
  have hRsw₂ (i : ι) (t : ℕ) (ht : 20 ≤ t) (hTb : t ≤ insideOutSpatialCap R δ) :
      (q : ℝ≥0∞) ≤ siteLaw p (openSurroundingCircuit (x i) t) := by
    apply hCircuit i t ht
    have h : (t : ℝ) ≤ R*δ/8 :=
      (Nat.cast_le.mpr hTb).trans (Nat.floor_le (show 0 ≤ R*δ/8 by positivity))
    nlinarith only [h,mul_le_mul_of_nonneg_left hδb'.le hR.le]
  exact ⟨conditional_jointCutoff_compare_proxy_power p hR hδ hRδ hδb hCut
      x z o ((f j).anchored R) hz0 hCenters' hDis' hMass hQ hQ₁ hRsw₁,
    conditional_proxy_compare_point_disk_arms_power p hR hν hRN hνδ hδb' x z o
      hCenters hDis hFar' hq hq₁ hK hPos hRsw₂ hRatio⟩

theorem eventual_normalizer_error {ι σ : Type*} [Fintype ι] [Nontrivial ι]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    {b₀ b Kcut c C M : ℝ} (hb : 0 < b) (hbb : b < b₀)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (he : C*b^(3/4 : ℝ) ≤ 1) (he₁ : armProductError (Fintype.card ι) (C*b^(3/4 : ℝ)) ≤ 1/2)
    (microscopic : LocatedMicroscopicArmBound f b₀ c C)
    (hM : ∀ j, ∀ᶠ R in atTop, scaledCutoffMass ((f j).p R) R Kcut ((f j).points R) ≤ M)
    (j : σ) :
    ∀ᶠ R in atTop,
      |scaledCutoffMass ((f j).p R) R Kcut ((f j).points R) -
        criticalArmNormalizer (Fintype.card ι) c b *
        ((siteLaw ((f j).p R))[|jointLocatedPointArms R ((f j).points R) z b]).real
          (euclideanJointCutoff R Kcut ((f j).points R))| ≤
      2*M*armProductError (Fintype.card ι) (C*b^(3/4 : ℝ)) := by
  filter_upwards [eventual_multipoint_arm_geometry (f j) (half_pos hb) (half_lt_self hb) hbb hSep,
    hM j,microscopic j b hb hbb] with R ⟨hR,hLocate,hDis,hFar⟩ hBound hMic
  exact disjointArmNormalizer_approx ((f j).p R) hR hb hc ((f j).points R) z
    (fun i => (hLocate i).trans_lt (half_lt_self hb)) hDis hFar
    (mul_nonneg hC (Real.rpow_nonneg hb.le _)) he he₁ hMic hBound

#print axioms eventual_multipoint_cutoff_replacements
#print axioms eventual_normalizer_error

end KiwiLean.R404.Triangular
