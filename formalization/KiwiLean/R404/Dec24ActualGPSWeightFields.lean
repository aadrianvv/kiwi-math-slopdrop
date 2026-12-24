import KiwiLean.R404.Dec24PhysicalCriticalWeights
import KiwiLean.R404.Dec24GPSCalibratedFields

/-! Read the actual paired fields of a signed stencil from separated
critical-state/single-annulus area tests. This is the `old` input of the
coupled signed/critical graph reduction, not a purported solution of
the remaining percolation estimates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
open Set Filter Real Metric MeasureTheory ProbabilityTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal NNReal Topology

def singleAreaCellValue (S : SignedAreaStencil) {R den : ℝ} (rp : 0 < R) (dp : 0 < den)
    (j : S.V × Bool) (v : ArmLabels) : ℝ :=
  (gpsPhysicalArea R (2*S.armScale/3) (S.cs j.1) (gpsCount rp dp)
    (shortcutThresholdConfig critical v) : Measure (ℝ × ℝ)).real
      (fixedGpsTile (if j.2 then S.rootScale else S.outerScale) S.spacing j.1)

private theorem pushTwice {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (Q : ProbabilityMeasure A) (f : A → B) (g : B → C) (mf : Measurable f) (mg : Measurable g) :
    (Q.map f).map g = Q.map (fun x => g (f x)) := by
  apply Subtype.ext
  exact Measure.map_map mg mf

set_option synthInstance.maxSize 1024 in
theorem critical_fields_from_single_annuli (S : SignedAreaStencil) {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (state : ℕ → ArmLabels → X) (ms : ∀ n, Measurable (state n)) (μ : ProbabilityMeasure X)
    {R den : ℕ → ℝ} (rp : ∀ n, 0 < R n) (dp : ∀ n, 0 < den n)
    {k A e : ℝ} (cal : Tendsto (fun n => (R n)^armExponent * den n) atTop (𝓝 k))
    (p : ℕ → Icc (0:ℝ) 1) (hp : 0 < S.spacing) (root : 0 ≤ S.rootScale) (outer : 0 ≤ S.outerScale)
    (A0 : 0 ≤ A) (size : A/(2*S.spacing)+1 ≤ (S.grid:ℝ)) (he : 2*S.spacing ≤ e)
    (eb : e ≤ (2*S.armScale/3)/4) (inO : ∀ n, ∀z∈S.crop (R n), ‖scaledEquilateral (R n) z‖ ≤ A)
    (inI : ∀ n, ∀z∈S.roots (R n), ‖scaledEquilateral (R n) z‖ ≤ A)
    (F : X → (S.V × Bool) → ℝ) (mF : ∀ j, Measurable (fun x => F x j))
    (marg : Tendsto (fun n => physicalLabels.map (state n)) atTop (𝓝 μ))
    (single : ∀ j, Tendsto (fun n => physicalLabels.map (fun v =>
      (state n v,S.singleAreaCellValue (rp n) (dp n) j v))) atTop (𝓝 (μ.map (fun x => (x,F x j))))) :
    Tendsto (fun n => physicalLabels.map (fun v => (state n v,(S.observe e (R n) (p n) v).2))) atTop
      (𝓝 (μ.map (fun x => (x,(fun i => k*F x (i,false)),(fun i => k*F x (i,true)))))) := by
  let c (n : ℕ) := (R n)^armExponent * den n
  let singleVal (n : ℕ) (v : ArmLabels) (j : S.V × Bool) := S.singleAreaCellValue (rp n) (dp n) j v
  let W (n : ℕ) (v : ArmLabels) := (S.observe e (R n) (p n) v).2
  have exactPair (n : ℕ) (v : ArmLabels) (i : S.V) :
      ((W n v).1 i,(W n v).2 i) = (c n*singleVal n v (i,false),c n*singleVal n v (i,true)) :=
    S.actual_two_cell_values (rp n) (dp n) hp root outer A0 size he eb (inO n) (inI n) i (p n) v
  have cn (n : ℕ) : c n ≠ 0 := (mul_pos (Real.rpow_pos_of_pos (rp n) _) (dp n)).ne'
  have wm (n : ℕ) : Measurable (W n) := (S.measure_observe e (R n) (p n)).snd
  have measurable_single (n) : Measurable (singleVal n) := by
    apply Measurable.of_eval
    rintro ⟨i,b⟩
    cases b
    · have eq : (fun v => singleVal n v (i,false)) = fun v => (W n v).1 i / c n := by
        funext v
        apply (eq_div_iff (cn n)).mpr
        exact (mul_comm _ _).trans (congrArg Prod.fst (exactPair n v i)).symm
      rw [eq]
      exact ((measurable_pi_apply i).comp (wm n).fst).div_const _
    · have eq : (fun v => singleVal n v (i,true)) = fun v => (W n v).2 i / c n := by
        funext v
        apply (eq_div_iff (cn n)).mpr
        exact (mul_comm _ _).trans (congrArg Prod.snd (exactPair n v i)).symm
      rw [eq]
      exact ((measurable_pi_apply i).comp (wm n).snd).div_const _
  let f (n : ℕ) (v : ArmLabels) := (state n v,singleVal n v)
  have mf (n) : Measurable (f n) := (ms n).prodMk (measurable_single n)
  let P (n : ℕ) := physicalLabels.map (f n)
  have marginal : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 μ) := by
    exact marg.congr (fun n => (pushTwice physicalLabels (f n) Prod.fst (mf n) measurable_fst).symm)
  have coord (j) : Tendsto (fun n => (P n).map (fun z => (z.1,z.2 j))) atTop
      (𝓝 (μ.map (fun x => (x,F x j)))) := by
    exact (single j).congr (fun n => (pushTwice physicalLabels (f n) _ (mf n)
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).symm)
  have H := GPSUnmarked.calibrated_two_window_fields P μ F mF marginal coord cal
  refine H.congr (fun n => ?_)
  dsimp only [P]
  rw [pushTwice physicalLabels (f n) _ (mf n) (by fun_prop)]
  apply congrArg (fun g => physicalLabels.map g)
  funext v
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    exact (congrArg Prod.fst (exactPair n v i)).symm
  · funext i
    exact (congrArg Prod.snd (exactPair n v i)).symm

#print axioms critical_fields_from_single_annuli
end KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
end
