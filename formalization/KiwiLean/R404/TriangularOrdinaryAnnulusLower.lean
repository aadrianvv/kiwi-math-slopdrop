import KiwiLean.R404.TriangularOrdinaryDiskLower

/-!
# Uniform small-radius annular lower estimates

The multipoint family is arbitrary. The small outer scale can
depend on the limiting parameter and the fixed multi-arm constant,
but not on a particular member of the family or a particular mark.
-/

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

variable {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
  {f : σ → NearCriticalMultipointPath z o lam} {b₀ c η K M D : ℝ}

def MultipointLocalRange (f : σ → NearCriticalMultipointPath z o lam)
    (b₀ c K M D : ℝ) : Prop :=
  ∀ j b, 0<b → b<b₀ → ∀ᶠ R in atTop,
    Pivotal.Ready ((f j).p R) (b*R) K M D ∧
    c/2 ≤ (10*b*R)^armExponent * euclideanArmProb ((f j).p R) (10*b*R)

theorem MultipointReady.localRange (ready : MultipointReady f b₀ K M D)
    (hb₀ : 0 < b₀) (hK : 1 ≤ K) (env : Pivotal.CriticalEnvelope M D)
    (hc : 0 < c) (hη : 0 < η) (disk : DiskPrefactor c η) :
    ∃ d ∈ Ioc (0:ℝ) b₀, MultipointLocalRange f d c K M D := by
  let B := Pivotal.pivotalSumConstant (Pivotal.completeCoeff M D K)
  let A := (|lam|+1)*B+1
  have nn : 0 ≤ B := Pivotal.pivotalSumConstant_nonneg
    ((zero_le_one.trans hK).trans (Pivotal.completeCoeff_ge _ _ _))
  have cen : CenteredMicroscopicArmBound f b₀ c A :=
    centeredMicroscopicArmBound_of_pivotal disk hη nn
      (centeredArmPivotalGrowth_of_armPower (ready.armPower env hK))
  have exp : 0 < (3/4:ℝ) := by norm_num
  have cont : Continuous (fun x : ℝ => A*(10*x)^(3/4:ℝ)) :=
    continuous_const.mul ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr exp.le))
  obtain ⟨u,hu,lim⟩ := Metric.continuousAt_iff.mp
    (cont.continuousAt (x := 0)) (c/2) (half_pos hc)
  refine ⟨min (b₀/5) u,⟨lt_min (by positivity) hu,
    (min_le_left _ _).trans (by linarith only [hb₀])⟩,?_⟩
  intro j b hb hbd
  have small : b < u := hbd.trans_le (min_le_right _ _)
  have size := hbd.trans_le (min_le_left _ _)
  have l := lim (show dist b (0:ℝ) < u by simpa [Real.dist_eq,abs_of_pos hb] using small)
  simp only [Real.dist_eq,mul_zero,Real.zero_rpow exp.ne',sub_zero] at l
  have cost : A*(10*b)^(3/4:ℝ) ≤ c/2 := (le_abs_self _).trans l.le
  filter_upwards [ready j b hb (by linarith only [hb,size]),
    cen j (10*b) (by positivity) (by linarith only [size])] with R good close
  exact ⟨good,by linarith only [(abs_le.mp close).1,cost]⟩

theorem MultipointMultiPower.range (multi : MultipointMultiPower f b₀ K)
    (hb₀ : 0 < b₀) (hK : 1 ≤ K) (hc : 0 < c) (hη : 0 < η) (disk : DiskPrefactor c η) :
    ∃ d ∈ Ioc (0:ℝ) b₀, ∃ M D : ℝ, Pivotal.CriticalEnvelope M D ∧
      MultipointLocalRange f d c K M D := by
  obtain ⟨M,D,env⟩ := Pivotal.criticalEnvelope_of_disk hc hη disk
  obtain ⟨u,hu,ready⟩ := multi.ready hb₀ hK M D
  obtain ⟨d,hd,h⟩ := ready.localRange hu.1 hK env hc hη disk
  exact ⟨d,⟨hd.1,hd.2.trans hu.2⟩,M,D,env,h⟩

/-- At fixed a and b the lower bound is uniform in all the marks.
The cut-off in R is allowed to depend on a,b and on the path. -/
theorem MultipointMultiPower.annulusLower (multi : MultipointMultiPower f b₀ K)
    (hb₀ : 0 < b₀) (hK : 1 ≤ K) (hc : 0 < c) (hη : 0 < η) (disk : DiskPrefactor c η) :
    ∃ bMax > 0, ∀ j (i : ι) (a b : ℝ), 0 < a → a < b → b < bMax →
      ∃ L > 0, ∀ᶠ R in atTop, L ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b) := by
  obtain ⟨d,hd,M,D,env,good⟩ := multi.range hb₀ hK hc hη disk
  refine ⟨d,hd.1,?_⟩
  intro j i a b ha hab hbd
  refine ⟨Pivotal.diskCoeff c M*(a/b)^armExponent,
    mul_pos (Pivotal.diskCoeff_pos hc env) (Real.rpow_pos_of_pos
      (div_pos ha (ha.trans hab)) _),?_⟩
  obtain ⟨C,_,round⟩ := (f j).boundedRounding
  filter_upwards [good j b (ha.trans hab) hbd,round,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (16/a),eventually_ge_atTop (2*C/a)] with R h rn hR size large
  exact Pivotal.disk_lower env hK h.1 h.2 hR (rn i) ha hab
    (by linarith only [(div_le_iff₀ ha).mp size])
    (by linarith only [(div_le_iff₀ ha).mp large])

end
end KiwiLean.R404.Triangular
