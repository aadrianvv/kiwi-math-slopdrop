import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# C¹ clipping and the flux lower-energy argument

A smooth-up-to-first-derivative clip avoids a Sobolev chain rule on the
finite collection of boxes. The clip is flat outside [0,1] and its derivative
lies between 0 and 1+ε². The abstract variational lemma then proves an energy
lower bound from the actual clipped competitor inequality, using only a
real infimum and a one-sided derivative at zero. It assumes neither the
conclusion nor existence of a harmonic energy minimizer.
-/

set_option autoImplicit false

open Set Filter Asymptotics
open scoped Topology

namespace KiwiLean.R400.RadialStarClip

noncomputable section

def relu (x : ℝ) : ℝ := max x 0

def squaredRelu (x : ℝ) : ℝ := relu x ^ 2

theorem squaredRelu_hasDerivAt (x : ℝ) :
    HasDerivAt squaredRelu (2*relu x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [show relu x = 0 from max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    simp [squaredRelu, relu, max_eq_right hy.le]
  · subst x
    have small : squaredRelu =o[𝓝 (0 : ℝ)] (fun y => y) := by
      apply isLittleO_iff.mpr
      intro c hc
      have nb : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ Metric.ball (0:ℝ) c :=
        Metric.ball_mem_nhds _ hc
      filter_upwards [nb] with y hy
      have h1 : relu y ≤ |y| := max_le (le_abs_self _) (abs_nonneg _)
      have h2 : |y| < c := by simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using hy
      have nonneg : 0 ≤ relu y := le_max_right _ _
      have norm : ‖squaredRelu y‖ ≤ |y|^2 := by
        rw [squaredRelu, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (relu y))]
        exact pow_le_pow_left₀ nonneg h1 2
      have norm2 : |y|^2 ≤ c*|y| := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right h2.le (abs_nonneg y)
      exact norm.trans (by simpa only [Real.norm_eq_abs] using norm2)
    have d : HasDerivAt squaredRelu 0 0 := by
      apply HasDerivAt.of_isLittleO
      simp only [show squaredRelu (0:ℝ) = 0 by simp [squaredRelu, relu], sub_zero, smul_zero]
      exact small
    simpa [relu] using d
  · rw [show relu x = x from max_eq_left hx.le]
    have d := (hasDerivAt_id x).pow 2
    have d' : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by norm_num at d ⊢; exact d
    apply d'.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [squaredRelu, relu, max_eq_left hy.le]

def shoulder (e : ℝ) : ℝ := e^2 / (2*(1+e^2))

theorem shoulder_pos {e : ℝ} (he : 0 < e) : 0 < shoulder e := by unfold shoulder; positivity

theorem shoulder_lt_half (e : ℝ) : shoulder e < 1/2 := by
  unfold shoulder
  apply (div_lt_iff₀ (by positivity)).mpr
  ring_nf
  linarith

/-- C¹ clipping function obtained by integrating two displaced clipped ramps. -/
def clipA (a x : ℝ) : ℝ :=
  (squaredRelu x - squaredRelu (x-a) - squaredRelu (x-(1-a)) + squaredRelu (x-1)) /
    (2*a*(1-a))

def clipAPrime (a x : ℝ) : ℝ :=
  (relu x - relu (x-a) - relu (x-(1-a)) + relu (x-1)) / (a*(1-a))

theorem clipA_hasDerivAt {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (clipA a) (clipAPrime a x) x := by
  have d0 := squaredRelu_hasDerivAt x
  have d1 := (squaredRelu_hasDerivAt (x-a)).comp x ((hasDerivAt_id x).sub_const a)
  have d2 := (squaredRelu_hasDerivAt (x-(1-a))).comp x ((hasDerivAt_id x).sub_const (1-a))
  have d3 := (squaredRelu_hasDerivAt (x-1)).comp x ((hasDerivAt_id x).sub_const 1)
  have h := (((d0.sub d1).sub d2).add d3).div_const (2*a*(1-a))
  refine h.congr_deriv ?_
  dsimp [clipAPrime]
  field_simp

private theorem step_eq_min {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    relu x - relu (x-a) = min (relu x) a := by
  by_cases hx : x ≤ 0
  · have h : x-a ≤ 0 := by linarith
    simp [relu, max_eq_right hx, max_eq_right h, min_eq_left ha]
  · have xp : 0 ≤ x := not_le.mp hx |>.le
    by_cases h : x ≤ a
    · simp [relu, max_eq_left xp, max_eq_right (sub_nonpos.mpr h), min_eq_left h]
    · simp [relu, max_eq_left xp, max_eq_left (sub_nonneg.mpr (not_le.mp h).le),
        min_eq_right (not_le.mp h).le]

theorem clipAPrime_bounds {a : ℝ} (ha : 0 < a) (hb : a < 1/2) (x : ℝ) :
    0 ≤ clipAPrime a x ∧ clipAPrime a x ≤ 1/(1-a) := by
  let S : ℝ → ℝ := fun y => min (relu y) a
  have mS : Monotone S := by
    intro u v huv
    exact min_le_min_right _ (max_le_max_right _ huv)
  have s0 (y : ℝ) : 0 ≤ S y := le_min (le_max_right _ _) ha.le
  have sa (y : ℝ) : S y ≤ a := min_le_right _ _
  have eq : clipAPrime a x = (S x - S (x-(1-a))) / (a*(1-a)) := by
    unfold clipAPrime
    dsimp [S]
    rw [← step_eq_min ha.le, ← step_eq_min ha.le]
    rw [show x-(1-a)-a = x-1 by ring]
    ring
  rw [eq]
  have pos : 0 < 1-a := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr (mS (by linarith))) (mul_nonneg ha.le pos.le)
  · apply (div_le_iff₀ (mul_pos ha pos)).mpr
    rw [show (1/(1-a) : ℝ) * (a*(1-a)) = a by field_simp]
    linarith [sa x, s0 (x-(1-a))]

theorem clipA_zero {a x : ℝ} (ha : 0 < a) (hb : a < 1/2) (hx : x ≤ 0) :
    clipA a x = 0 := by
  have h1 : x-a ≤ 0 := by linarith
  have h2 : x-(1-a) ≤ 0 := by linarith
  have h3 : x-1 ≤ 0 := by linarith
  simp [clipA, squaredRelu, relu, max_eq_right hx, max_eq_right h1, max_eq_right h2, max_eq_right h3]

theorem clipA_one {a x : ℝ} (ha : 0 < a) (hb : a < 1/2) (hx : 1 ≤ x) :
    clipA a x = 1 := by
  have h0 : 0 ≤ x := by linarith
  have h1 : 0 ≤ x-a := by linarith
  have h2 : 0 ≤ x-(1-a) := by linarith
  have h3 : 0 ≤ x-1 := by linarith
  simp only [clipA, squaredRelu, relu, max_eq_left h0, max_eq_left h1, max_eq_left h2, max_eq_left h3]
  have pos : 0 < 1-a := by linarith
  field_simp
  ring

def clip (e x : ℝ) : ℝ := clipA (shoulder e) x
def clipPrime (e x : ℝ) : ℝ := clipAPrime (shoulder e) x

theorem clip_hasDerivAt {e : ℝ} (he : 0 < e) (x : ℝ) :
    HasDerivAt (clip e) (clipPrime e x) x :=
  clipA_hasDerivAt (shoulder_pos he) x

theorem clip_contDiff {e : ℝ} (he : 0 < e) : ContDiff ℝ 1 (clip e) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (clip_hasDerivAt he x).differentiableAt, ?_⟩
  have eq : deriv (clip e) = clipPrime e := funext fun x => (clip_hasDerivAt he x).deriv
  rw [eq]
  unfold clipPrime clipAPrime relu
  fun_prop

theorem clipPrime_bounds {e : ℝ} (he : 0 < e) (x : ℝ) :
    0 ≤ clipPrime e x ∧ clipPrime e x ≤ 1+e^2 := by
  obtain ⟨h0,h1⟩ := clipAPrime_bounds (shoulder_pos he) (shoulder_lt_half e) x
  refine ⟨h0, h1.trans ?_⟩
  have pos : 0 < 1 - shoulder e := by linarith [shoulder_lt_half e]
  apply (div_le_iff₀ pos).mpr
  have eq : (1+e^2)*(1-shoulder e) = 1+e^2/2 := by
    unfold shoulder
    field_simp
    ring
  rw [eq]
  nlinarith [sq_nonneg e]

theorem clip_zero {e x : ℝ} (he : 0 < e) (hx : x ≤ 0) : clip e x = 0 :=
  clipA_zero (shoulder_pos he) (shoulder_lt_half e) hx

theorem clip_one {e x : ℝ} (he : 0 < e) (hx : 1 ≤ x) : clip e x = 1 :=
  clipA_one (shoulder_pos he) (shoulder_lt_half e) hx

/-- Abstract cutoff principle: if clipping admits the displayed first-order
competitors, the flux lower-bounds every original energy. No minimizing trial
or harmonic extension is required. -/
theorem energy_least_lower_of_clipped_competitors {A : Type*} (E : A → ℝ)
    (nonneg : ∀ v, 0 ≤ E v) (F C : ℝ)
    (compete : ∀ (v : A) (e : ℝ), 0 < e → ∃ u : A,
      E u ≤ (1+e^2)^2*((1+e)^2*E v - 2*e*(1+e)*F+e^2*C))
    (v₀ : A) : F ≤ E v₀ := by
  let m := sInf (range E)
  have ne : (range E).Nonempty := ⟨E v₀, ⟨v₀,rfl⟩⟩
  have bdd : BddBelow (range E) := ⟨0, by rintro _ ⟨v,rfl⟩; exact nonneg v⟩
  have lo (v : A) : m ≤ E v := csInf_le bdd ⟨v,rfl⟩
  let P : ℝ → ℝ := fun e => (1+e^2)^2*((1+e)^2*m - 2*e*(1+e)*F+e^2*C)
  have compM (e : ℝ) (he : 0 < e) : m ≤ P e := by
    let a := (1+e^2)^2*(1+e)^2
    let b := (1+e^2)^2*(-2*e*(1+e)*F+e^2*C)
    have pa : 0 < a := by dsimp [a]; positivity
    have bound (v : A) : (m-b)/a ≤ E v := by
      obtain ⟨u, hu⟩ := compete v e he
      have rewrite : (1+e^2)^2*((1+e)^2*E v-2*e*(1+e)*F+e^2*C) = E v*a+b := by
        dsimp [a,b]
        ring
      rw [rewrite] at hu
      exact (div_le_iff₀ pa).mpr (by linarith [lo u, hu])
    have low : (m-b)/a ≤ m := le_csInf ne (by rintro _ ⟨v,rfl⟩; exact bound v)
    have step : m-b ≤ m*a := (div_le_iff₀ pa).mp low
    have rewrite : m*a+b = P e := by dsimp [P,a,b]; ring
    exact (by linarith [step] : m ≤ m*a+b).trans_eq rewrite
  have P0 : P 0 = m := by simp [P]
  have min : IsMinOn P (Ici 0) 0 := by
    intro e he
    rw [P0]
    rcases eq_or_lt_of_le (show 0 ≤ e from he) with rfl | he
    · exact P0.ge
    · exact compM e he
  have d : HasDerivAt P (2*(m-F)) 0 := by
    have id0 := hasDerivAt_id (0 : ℝ)
    have first := ((id0.pow 2).const_add 1).pow 2
    have b1 := ((id0.const_add 1).pow 2).mul_const m
    have b2 := ((id0.const_mul 2).mul (id0.const_add 1)).mul_const F
    have b3 := (id0.pow 2).mul_const C
    have h := first.mul ((b1.sub b2).add b3)
    refine h.congr_deriv ?_
    norm_num
    ring
  have direction : (1:ℝ) ∈ posTangentConeAt (Ici 0) (0:ℝ) := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Ici_self
  have slope := min.isLocalMinOn.hasFDerivWithinAt_nonneg
    d.hasFDerivAt.hasFDerivWithinAt direction
  have nonnegative : 0 ≤ 2*(m-F) := by simpa using slope
  exact (by linarith : F ≤ m).trans (lo v₀)

end

end KiwiLean.R400.RadialStarClip
