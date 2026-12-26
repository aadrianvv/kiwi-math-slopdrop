import KiwiLean.R406.RayOrders
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Liouville

/-! A sector maximum principle, allowing a holomorphic divisor of modulus
at least one on the sector. The logarithm of the radius gives the horizontal
strip to which the Phragmén–Lindelöf principle applies. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Asymptotics

def RayDecay (f : ℂ → ℂ) (x : ℝ) : Prop :=
  Tendsto (fun r => f (ray x r)) atTop (𝓝 0)

def SectorBound (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc a b, ∀ r : ℝ, 0 < r → ‖f (ray t r)‖ ≤ B

lemma ray_exp (z : ℂ) : ray z.im (exp z.re) = -Complex.exp z := by
  rw [ray,rot,Complex.ofReal_exp,neg_mul,←Complex.exp_add,Complex.re_add_im]

lemma ray_log {r : ℝ} (rp : 0 < r) (t : ℝ) :
    -Complex.exp ((log r:ℂ) + t * Complex.I) = ray t r := by
  rw [←ray_exp]
  simp [exp_log rp]

lemma RayDecay.bounded {f : ℂ → ℂ} {a : ℝ} (ha : RayDecay f a)
    (cf : ContinuousOn (fun r => f (ray a r)) (Ici 0)) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r → ‖f (ray a r)‖ ≤ B := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (ha.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp)))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cf.mono (Icc_subset_Ici_self : Icc 0 R ⊆ Ici 0))
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun r rp => ?_⟩
  rcases le_total R r with hr|hr
  · exact (hR r hr).le.trans (le_max_right _ _)
  · exact (hC r ⟨rp.le,hr⟩).trans (le_max_left _ _)

lemma sector_bound_div {f g : ℂ → ℂ} {ρ a b : ℝ} (rp : 0 < ρ) (ab : a < b)
    (width : ρ * (b-a) < π) (o : OrderAtMost f ρ)
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (pos : ∀ t ∈ Icc a b, ∀ r : ℝ, 0 ≤ r → 1 ≤ ‖g (ray t r)‖)
    (ha : RayDecay (fun z => f z / g z) a)
    (hb : RayDecay (fun z => f z / g z) b) :
    SectorBound (fun z => f z / g z) a b := by
  let F (z : ℂ) := f (-Complex.exp z) / g (-Complex.exp z)
  have bd (z : ℂ) (h : z.im ∈ Icc a b) : 1 ≤ ‖g (-Complex.exp z)‖ := by
    rw [←ray_exp]
    exact pos _ h _ (exp_pos _).le
  have H : DiffContOnCl ℂ F (Complex.im ⁻¹' Ioo a b) := by
    have d : Differentiable ℂ (fun z => -Complex.exp z) := Complex.differentiable_exp.neg
    apply DifferentiableOn.diffContOnCl
    apply (df.comp d).differentiableOn.div (dg.comp d).differentiableOn
    intro z hz
    have hz' : z.im ∈ Icc a b :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_im) hz
    exact norm_pos_iff.mp (zero_lt_one.trans_le (bd z hz'))
  have cont (t : ℝ) (ht : t ∈ Icc a b) :
      ContinuousOn (fun r => f (ray t r) / g (ray t r)) (Ici 0) :=
    (df.continuous.comp (ray_continuous t)).continuousOn.div
      (dg.continuous.comp (ray_continuous t)).continuousOn
      fun r hr => norm_pos_iff.mp (zero_lt_one.trans_le (pos t ht r hr))
  obtain ⟨A,ap,hA⟩ := ha.bounded (cont a (left_mem_Icc.mpr ab.le))
  obtain ⟨B,-,hB⟩ := hb.bounded (cont b (right_mem_Icc.mpr ab.le))
  obtain ⟨c,hc,cl⟩ := exists_between ((lt_div_iff₀ (sub_pos.mpr ab)).mpr width)
  obtain ⟨M,mp,hm⟩ := o c hc
  suffices U : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → ‖F z‖ ≤ max A B by
    refine ⟨_,ap.trans_le (le_max_left A B),fun t ht r hr => ?_⟩
    rw [←ray_log hr]
    exact U _ (by simpa using ht.1) (by simpa using ht.2)
  intro z za zb
  refine PhragmenLindelof.horizontal_strip H ⟨c,cl,2*M,?_⟩ ?_ ?_ za zb
  · apply IsBigO.of_norm_eventuallyLE
    apply eventually_inf_principal.mpr
    apply Eventually.of_forall
    intro w hw
    have W := bd w (Ioo_subset_Icc_self hw)
    have cp := rp.trans hc
    have exp1 : 1 ≤ exp (c*|w.re|) := one_le_exp_iff.mpr (by positivity)
    have exp2 : exp (c*w.re) ≤ exp (c*|w.re|) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) cp.le)
    simp only [F,norm_div]
    apply (div_le_self (norm_nonneg _) W).trans
    apply (hm _).trans
    rw [norm_neg,Complex.norm_exp,rpow_def_of_pos (exp_pos _),log_exp,mul_comm w.re c]
    apply exp_le_exp.mpr
    nlinarith
  · intro w hw
    unfold F
    rw [←ray_exp,hw]
    exact (hA _ (exp_pos _)).trans (le_max_left _ _)
  · intro w hw
    unfold F
    rw [←ray_exp,hw]
    exact (hB _ (exp_pos _)).trans (le_max_right _ _)

end KiwiLean.R406
