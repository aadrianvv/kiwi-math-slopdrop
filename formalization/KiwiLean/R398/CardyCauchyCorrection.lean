import KiwiLean.R398.CardyCauchyDisc
import KiwiLean.R398.CardyCauchyContinuity
import KiwiLean.R398.CardyInterpolation
import KiwiLean.R398.CardyMoreraLine
import Mathlib.Analysis.Complex.Conformal

/-! Exact Cauchy correction of a piecewise affine primitive.
On the interior of a cell the antiholomorphic slope is constant;
the local disk potential cancels it. The remainder is holomorphic
there, and continuity removes the straight mesh edges and the
countable set of vertices. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex MeasureTheory Filter
open scoped ENNReal ComplexConjugate Topology
noncomputable section

theorem integral_cauchy_ball {z c : ℂ} {r : ℝ} (hz : z ∈ ball c r) :
    (∫ w : ℂ in ball c r, (z-w)⁻¹) = (Real.pi:ℂ)*conj (z-c) := by
  let F : ℂ → ℂ := (ball 0 r).indicator (fun u : ℂ => ((z-c)-u)⁻¹)
  have hz' : z-c ∈ ball (0:ℂ) r := by simpa only [mem_ball,dist_eq_norm,sub_zero] using hz
  have em : MeasurableEmbedding (fun w : ℂ => w-c) :=
    (Homeomorph.addRight (-c)).measurableEmbedding
  have mp : MeasurePreserving (fun w : ℂ => w-c) volume volume :=
    ⟨measurable_id.sub_const c,by simpa only [sub_eq_add_neg] using
      (map_add_right_eq_self (volume : Measure ℂ) (-c))⟩
  have eq : (ball c r).indicator (fun w : ℂ => (z-w)⁻¹) =
      fun w : ℂ => F (w-c) := by
    funext w
    have d : w ∈ ball c r ↔ w-c ∈ ball (0:ℂ) r := by
      simp only [mem_ball,dist_eq_norm,sub_zero]
    have e : (z-c)-(w-c) = z-w := by ring
    simp [F,indicator,d,e]
  rw [← integral_indicator measurableSet_ball,eq,mp.integral_comp em F]
  change (∫ u : ℂ, (ball (0:ℂ) r).indicator (fun w : ℂ => ((z-c)-w)⁻¹) u) = _
  rw [integral_indicator measurableSet_ball]
  exact integral_cauchy_ball_origin hz'

theorem cauchyPotential_ball_const {z c a : ℂ} {r : ℝ} (hz : z ∈ ball c r) :
    cauchyPotential ((ball c r).indicator (fun _ : ℂ => a)) z = a*conj (z-c) := by
  unfold cauchyPotential
  have eq : (fun w : ℂ => (z-w)⁻¹*(ball c r).indicator (fun _ : ℂ => a) w) =
      (ball c r).indicator (fun w : ℂ => (z-w)⁻¹*a) := by
    funext w
    by_cases hw : w ∈ ball c r <;> simp [indicator,hw]
  rw [eq,integral_indicator measurableSet_ball,integral_mul_const,integral_cauchy_ball hz]
  field_simp

def cauchyCorrect (G g : ℂ → ℂ) (z : ℂ) : ℂ := G z - cauchyPotential g z

theorem cauchyCorrect_differentiable {G g : ℂ → ℂ} (gm : Measurable g) (gi : Integrable g)
    {B : ℝ} (bound : ∀ w, ‖g w‖ ≤ B) {z : ℂ} {r : ℝ} (rp : 0 < r)
    (constant : ∀ w ∈ ball z r, g w = g z) {A : ℂ →L[ℝ] ℂ} (hG : HasFDerivAt G A z)
    (anti : antiSlope A = g z) : DifferentiableAt ℂ (cauchyCorrect G g) z := by
  let L : ℂ → ℂ := (ball z r).indicator g
  let R : ℂ → ℂ := (ball z r)ᶜ.indicator g
  have Lm : Measurable L := gm.indicator measurableSet_ball
  have Rm : Measurable R := gm.indicator measurableSet_ball.compl
  have Li : Integrable L := gi.indicator measurableSet_ball
  have Ri : Integrable R := gi.indicator measurableSet_ball.compl
  have Lb (w : ℂ) : ‖L w‖ ≤ B := by
    by_cases hw : w ∈ ball z r
    · simpa only [L,indicator_of_mem hw] using bound w
    · simpa only [L,indicator_of_notMem hw,norm_zero] using (norm_nonneg _).trans (bound w)
  have Rb (w : ℂ) : ‖R w‖ ≤ B := by
    by_cases hw : w ∈ (ball z r)ᶜ
    · simpa only [R,indicator_of_mem hw] using bound w
    · simpa only [R,indicator_of_notMem hw,norm_zero] using (norm_nonneg _).trans (bound w)
  have split (w : ℂ) : cauchyPotential g w = cauchyPotential L w + cauchyPotential R w := by
    have eq : L + R = g := by
      funext w
      change L w + R w = g w
      by_cases hw : w ∈ ball z r
      · have hnot : w ∉ (ball z r)ᶜ := notMem_compl_iff.mpr hw
        simp only [L,R,indicator_of_mem hw,indicator_of_notMem hnot,add_zero]
      · have hyes : w ∈ (ball z r)ᶜ := hw
        simp only [L,R,indicator_of_notMem hw,indicator_of_mem hyes,zero_add]
    rw [← eq, cauchyPotential_add (integrable_cauchy Lm Li Lb w) (integrable_cauchy Rm Ri Rb w)]
  have lc (w : ℂ) (hw : w ∈ ball z r) : cauchyPotential L w = g z*conj (w-z) := by
    have eq : L = (ball z r).indicator (fun _ : ℂ => g z) := by
      funext u
      by_cases hu : u ∈ ball z r
      · simp only [L,indicator_of_mem hu,constant u hu]
      · simp only [L,indicator_of_notMem hu]
    rw [eq]
    exact cauchyPotential_ball_const hw
  have off : ∀ w ∈ ball z (2*(r/2)), R w=0 := by
    intro w hw
    rw [show 2*(r/2)=r by ring] at hw
    exact indicator_of_notMem (notMem_compl_iff.mpr hw) g
  have holR := cauchyPotential_differentiableAt Rm Ri (by positivity : 0 < r/2) off
  let C : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : HasFDerivAt (fun w : ℂ => conj w) C z := C.hasFDerivAt
  have ha : HasFDerivAt (fun w : ℂ => g z*conj (w-z)) ((g z) • C) z := by
    have eq : (fun w : ℂ => g z*conj (w-z)) = (g z) • (fun w : ℂ => conj w - conj z) := by
      funext w
      rw [Pi.smul_apply,smul_eq_mul,map_sub]
    rw [eq]
    exact (hc.sub_const (conj z)).const_smul (g z)
  let A₁ : ℂ →L[ℝ] ℂ := A - g z • C
  have a₁ (w : ℂ) : A₁ w = holSlope A*w := by
    change A w - g z*conj w = _
    rw [wirtinger_eval,anti,add_sub_cancel_right]
  have commute : A₁ Complex.I = Complex.I • A₁ 1 := by
    rw [a₁,a₁,mul_one,smul_eq_mul,mul_comm]
  have hA₁ : HasFDerivAt (fun w => G w-g z*conj (w-z)) A₁ z := hG.sub ha
  have holA₁ := (hA₁.complexOfReal_hasFDerivAt commute).differentiableAt
  apply (holA₁.sub holR).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z rp] with w hw
  rw [cauchyCorrect,split w,lc w hw]
  change G w - (g z*conj (w-z) + cauchyPotential R w) =
    G w - g z*conj (w-z) - cauchyPotential R w
  ring

/-- All input about cells is deterministic. Off a countable set of
vertices, allow a single local edge line. Away from that line the
primitive has its real affine derivative and the antiholomorphic
coefficient is locally constant. -/
def LocalAffineCells (U bad : Set ℂ) (G g : ℂ → ℂ) : Prop :=
  ∀ z ∈ U ∩ badᶜ, ∃ (v : ℂ) (r : ℝ), v ≠ 0 ∧ 0 < r ∧ ball z r ⊆ U ∧
    ∀ w ∈ ball z r, ((w-z)/v).im ≠ 0 →
      ∃ (A : ℂ →L[ℝ] ℂ) (s : ℝ), 0 < s ∧ HasFDerivAt G A w ∧ antiSlope A = g w ∧
        ∀ x ∈ ball w s, g x = g w

theorem cauchyCorrect_differentiableOn {G g : ℂ → ℂ} {U bad : Set ℂ}
    (ho : IsOpen U) (hc : ContinuousOn G U) (count : bad.Countable)
    (gm : Measurable g) (gi : Integrable g) {B : ℝ} (bound : ∀ w, ‖g w‖ ≤ B)
    (cells : LocalAffineCells U bad G g) :
    DifferentiableOn ℂ (cauchyCorrect G g) U := by
  have cc : ContinuousOn (cauchyCorrect G g) U :=
    hc.sub (cauchyPotential_continuous gm gi bound).continuousOn
  apply differentiableOn_of_off_lines_and_countable ho count cc
  intro z hz
  obtain ⟨v,r,vn,rp,s,loc⟩ := cells z hz
  refine ⟨v,r,vn,rp,s,?_⟩
  intro w hw near
  obtain ⟨A,t,tp,AG,ag,const⟩ := loc w hw near
  exact cauchyCorrect_differentiable gm gi bound tp const AG ag

theorem cauchyCorrect_uniform {G g : ℂ → ℂ} {U bad : Set ℂ} {R B : ℝ}
    (Rp : 0 < R) (inBall : U ⊆ ball 0 R) (ho : IsOpen U) (hc : ContinuousOn G U)
    (count : bad.Countable) (gm : Measurable g) (bound : ∀ w, ‖g w‖ ≤ B)
    (support : ∀ w ∉ ball (0:ℂ) R, g w=0) (cells : LocalAffineCells U bad G g) :
    DifferentiableOn ℂ (cauchyCorrect G g) U ∧
      ∀ z ∈ U, ‖cauchyCorrect G g z-G z‖ ≤ 4*R*B := by
  have gi : Integrable g := by
    apply Integrable.mono' ((integrableOn_const (s := ball (0:ℂ) R) (C := B) measure_ball_ne_top).integrable_indicator measurableSet_ball)
      gm.aestronglyMeasurable
    filter_upwards with w
    by_cases hw : w ∈ ball (0:ℂ) R
    · simpa only [indicator_of_mem hw] using bound w
    · simp [indicator_of_notMem hw,support w hw]
  refine ⟨cauchyCorrect_differentiableOn ho hc count gm gi bound cells,fun z hz => ?_⟩
  have sub : ball (0:ℂ) R ⊆ ball z (2*R) := by
    intro w hw
    have h := dist_triangle w 0 z
    rw [dist_comm (0:ℂ) z] at h
    have zR : dist z 0 < R := inBall hz
    change dist w 0 < R at hw
    change dist w z < 2*R
    linarith only [h,zR,hw]
  have cut : ∀ w ∉ ball z (2*R), g w = 0 := fun w hw => support w fun hs => hw (sub hs)
  have lim := (cauchyPotential_bound gm (by positivity : 0 < 2*R) bound cut).2
  rw [cauchyCorrect,show G z-cauchyPotential g z-G z = -cauchyPotential g z by ring,norm_neg]
  simpa only [show (2:ℝ)*(2*R)=4*R by ring] using lim

#print axioms cauchyPotential_ball_const
#print axioms cauchyCorrect_differentiableOn
#print axioms cauchyCorrect_uniform

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

