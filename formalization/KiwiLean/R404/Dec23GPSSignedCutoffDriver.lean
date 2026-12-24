import KiwiLean.R404.Dec23GPSTwoSidedClocks
import KiwiLean.R404.Dec23GPSPhysicalSpaceTime

/-! Conditional product of the positive and negative first-activation fields.
Cutoffs and tests can depend on the complete critical field and need not
be monotone or local. The uniform error is independent of the number of
candidate vertices and does not assume integrability of their count. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace KiwiLean.R404.Triangular.GPSMarks

def twoTest (S : Finset Site) (f g : Config → Site → Bias → ℝ) (p : Config × ClockPair) :=
  testField S f (p.1,p.2.1) * testField S g (p.1,p.2.2)
def signedLaplace (S : Finset Site) (f g : Config → Site → Bias → ℝ) :=
  ∫ m, twoTest S f g (twoData m) ∂clockPairLaw

theorem testField_mem (S : Finset Site) {f : Config → Site → Bias → ℝ}
    (nn : ∀ w i, i∈S → ∀ u,0≤f w i u) (p : Config × Marks) : testField S f p∈Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Finset.sum_nonneg fun i _ => nn p.1 i i.property (p.2 i)))⟩

theorem integral_testField (S : Finset Site) {f : Config → Site → Bias → ℝ}
    (mf : measurableStimulus f) (w : Config) :
    (∫ m, testField S f (w,m) ∂markLaw) = spaceTimeLaplace S (f w) := by
  let L (u : S → Bias) := Real.exp (-(∑ i : S, f w i (u i)))
  have ml : Measurable L := Real.continuous_exp.measurable.comp ((Finset.measurable_fun_sum _
    (fun (i:S) _ => (mf i).comp (measurable_const.prodMk (measurable_pi_apply i)))).neg)
  exact integral_restrict_infinitePi (fun _ : Site => (volume : Measure Bias)) (s:=S) (f:=L) ml.aestronglyMeasurable

theorem signed_laplace_exact (S : Finset Site) {f g : Config → Site → Bias → ℝ}
    (mf : measurableStimulus f) (mg : measurableStimulus g)
    (nf : ∀ w i, i∈S → ∀ u,0≤f w i u) (ng : ∀ w i, i∈S → ∀ u,0≤g w i u) :
    signedLaplace S f g = ∫ w, spaceTimeLaplace S (f w)*spaceTimeLaplace S (g w) ∂siteLaw half := by
  have B : Measurable (twoTest S f g) := ((measurable_testField S mf).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    ((measurable_testField S mg).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have I : Integrable (twoTest S f g) ((siteLaw half).prod clockPairLaw) := by
    refine (integrable_const 1).mono' B.aestronglyMeasurable (Eventually.of_forall (fun p => ?_))
    have F := testField_mem S nf (p.1,p.2.1)
    have G := testField_mem S ng (p.1,p.2.2)
    exact (abs_of_nonneg (mul_nonneg F.1 G.1)).trans_le ((mul_le_of_le_one_right F.1 G.2).trans F.2)
  unfold signedLaplace
  rw [← integral_map physical_two_clocks.measurable.aemeasurable B.aestronglyMeasurable,
    physical_two_clocks.map_eq,integral_prod _ I]
  apply integral_congr_ae (Eventually.of_forall (fun w => ?_))
  exact (integral_prod_mul (μ:=markLaw) (ν:=markLaw) (fun u => testField S f (w,u))
    (fun u => testField S g (w,u))).trans (congrArg₂ _ (integral_testField S mf w) (integral_testField S mg w))

theorem conditional_laplace_meas (S : Finset Site) {f : Config → Site → Bias → ℝ} (mf : measurableStimulus f) :
    Measurable (fun w => spaceTimeLaplace S (f w)) := by
  have H := (measurable_testField S mf).stronglyMeasurable.integral_prod_right' (ν:=markLaw)
  simpa only [integral_testField S mf] using H.measurable

theorem spaceTimeLaplace_mem (S : Finset Site) {f : Config → Site → Bias → ℝ}
    (mf : measurableStimulus f) (nf : ∀ w i, i∈S → ∀ u,0≤f w i u) (w : Config) :
    spaceTimeLaplace S (f w)∈Icc (0:ℝ) 1 := by
  rw [← integral_testField S mf w]
  have I : Integrable (fun m => testField S f (w,m)) markLaw :=
    (integrable_const 1).mono' ((measurable_testField S mf).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun m => (abs_of_nonneg (testField_mem S nf (w,m)).1).trans_le (testField_mem S nf (w,m)).2)
  exact ⟨integral_nonneg (fun m => (testField_mem S nf (w,m)).1),
    (integral_mono I (integrable_const (1:ℝ)) (fun m => (testField_mem S nf (w,m)).2)).trans_eq (by simp)⟩

theorem signed_laplace_bound (S : Finset Site) {f g : Config → Site → Bias → ℝ}
    (mf : measurableStimulus f) (mg : measurableStimulus g)
    (nf : ∀ w i, i∈S → ∀ u,0≤f w i u) (ng : ∀ w i, i∈S → ∀ u,0≤g w i u)
    (q h : Bias) (lq : q.val≤1/2) (lh : h.val≤1/2)
    (sf : ∀ w i, i∈S → ∀ u, q<u → f w i u=0) (sg : ∀ w i, i∈S → ∀ u, h<u → g w i u=0) :
    |signedLaplace S f g - ∫ w, Real.exp (-(spaceTimeMass S (f w)+spaceTimeMass S (g w))) ∂siteLaw half| ≤
      2*(q.val+h.val) := by
  let L (u : Config → Site → Bias → ℝ) (w : Config) := spaceTimeLaplace S (u w)
  let A (u : Config → Site → Bias → ℝ) (w : Config) := spaceTimeMass S (u w)
  have MN {u : Config → Site → Bias → ℝ} (mu : measurableStimulus u) : Measurable (A u) :=
    Finset.measurable_fun_sum _ (fun i _ =>
      (measurable_const.sub (Real.continuous_exp.measurable.comp (mu i).neg)).stronglyMeasurable.integral_prod_right'.measurable)
  have AN {u : Config → Site → Bias → ℝ} (nu : ∀ w i, i∈S → ∀ v,0≤u w i v) (w : Config) : 0≤A u w :=
    Finset.sum_nonneg (fun i hi => integral_nonneg (fun v => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nu w i hi v)))))
  let ef (u : Config → Site → Bias → ℝ) (w : Config) := Real.exp (-A u w)
  let B w := Real.exp (-(A f w+A g w))
  have J : Integrable (fun w => L f w * L g w) (siteLaw half) := by
    apply (integrable_const 1).mono' ((conditional_laplace_meas S mf).mul (conditional_laplace_meas S mg)).aestronglyMeasurable
    refine Eventually.of_forall (fun w => ?_)
    have F := spaceTimeLaplace_mem S mf nf w
    have G := spaceTimeLaplace_mem S mg ng w
    exact (abs_of_nonneg (mul_nonneg F.1 G.1)).trans_le ((mul_le_of_le_one_right F.1 G.2).trans F.2)
  have IB : Integrable B (siteLaw half) := by
    apply (integrable_const 1).mono' (Real.continuous_exp.measurable.comp ((MN mf).add (MN mg)).neg).aestronglyMeasurable
    exact Eventually.of_forall (fun w => (abs_of_pos (Real.exp_pos _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (AN nf w) (AN ng w)))))
  rw [signed_laplace_exact S mf mg nf ng]
  change |(∫ w, L f w * L g w ∂siteLaw half)-∫ w, B w ∂siteLaw half| ≤ _
  rw [← integral_sub J IB]
  have H (w : Config) : ‖L f w*L g w-B w‖ ≤ 2*(q.val+h.val) := by
    have F := spaceTime_poisson_bound S q lq (f w) (fun i _ => (mf i).comp (measurable_const.prodMk measurable_id)) (nf w) (sf w)
    have G := spaceTime_poisson_bound S h lh (g w) (fun i _ => (mg i).comp (measurable_const.prodMk measurable_id)) (ng w) (sg w)
    have gB := spaceTimeLaplace_mem S mg ng w
    have fe : ef f w ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (AN nf w))⟩
    have e : B w = ef f w * ef g w := by dsimp [B,ef]; rw [neg_add,Real.exp_add]
    rw [Real.norm_eq_abs,e,show L f w*L g w-ef f w*ef g w =
      (L f w-ef f w)*L g w+ef f w*(L g w-ef g w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg gB.1,abs_of_nonneg fe.1]
    have HF := (mul_le_of_le_one_right (abs_nonneg (L f w-ef f w)) gB.2).trans F
    have HG := (mul_le_of_le_one_left (abs_nonneg (L g w-ef g w)) fe.2).trans G
    linarith only [HF,HG]
  simpa using norm_integral_le_of_norm_le_const (μ:=siteLaw half) (f:=fun w => L f w*L g w-B w) (Eventually.of_forall H)

#print axioms signed_laplace_exact
#print axioms signed_laplace_bound
end KiwiLean.R404.Triangular.GPSMarks
