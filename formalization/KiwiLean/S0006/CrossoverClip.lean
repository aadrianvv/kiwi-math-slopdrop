import KiwiLean.S0006.CrossoverEnvelope
import KiwiLean.S0006.FixedDistance
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-! Exact convex filling of the central waist of the original near-critical
hourglass. The squared-radius completed-square identity gives a purely
algebraic proof of convexity, without second-derivative arguments. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped symmDiff ENNReal
set_option linter.unusedSectionVars false

noncomputable def crossMaxSq (α : ℝ) : ℝ := 1/(4*α*(1-α))

noncomputable def crossClipRadiusSq (α z : ℝ) : ℝ :=
    crossMaxSq α - (1-α)/(4*α)*(max (Real.sqrt (1+4*α*z^2)-α/(1-α)) 0)^2

noncomputable def crossOriginalProduct (F : Type*) [NormedAddCommGroup F] (α : ℝ) : Set (ℝ × F) :=
    {p | ‖p.2‖^2≤crossRadiusSq α p.1}

noncomputable def crossClipProduct (F : Type*) [NormedAddCommGroup F] (α : ℝ) : Set (ℝ × F) :=
    {p | ‖p.2‖^2≤crossClipRadiusSq α p.1}

lemma crossRootConvex (α : ℝ) (ha : 0≤α) :
    ConvexOn ℝ univ (fun z : ℝ => Real.sqrt (1+4*α*z^2)) := by
  let c := Real.sqrt (4*α)
  have hc : c^2=4*α := Real.sq_sqrt (by positivity)
  have hnorm (z : ℝ) : ‖toLp 2 ((1:ℝ),c*z)‖=Real.sqrt (1+4*α*z^2) := by
    rw [←Real.sqrt_sq (norm_nonneg (toLp 2 ((1:ℝ),c*z)))]
    congr 1
    have hh := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 ((1:ℝ),c*z))
    change ‖toLp 2 ((1:ℝ),c*z)‖^2=‖(1:ℝ)‖^2+‖c*z‖^2 at hh
    rw [Real.norm_eq_abs,abs_one,one_pow,Real.norm_eq_abs,sq_abs,mul_pow,hc] at hh
    exact hh
  refine ⟨convex_univ,?_⟩
  intro z hz w hw a b ha' hb' hab
  change Real.sqrt (1+4*α*(a*z+b*w)^2)≤a*Real.sqrt (1+4*α*z^2)+b*Real.sqrt (1+4*α*w^2)
  rw [← hnorm,← hnorm,←hnorm]
  have heq : toLp 2 ((1:ℝ),c*(a*z+b*w)) = a • toLp 2 ((1:ℝ),c*z)+b • toLp 2 ((1:ℝ),c*w) := by
    apply (WithLp.ofLp_injective (p:=2))
    simp [WithLp.ofLp_add,WithLp.ofLp_smul,hab]
    ring
  rw [heq]
  calc
    _ ≤ ‖a • toLp 2 ((1:ℝ),c*z)‖+‖b • toLp 2 ((1:ℝ),c*w)‖ := norm_add_le _ _
    _ = _ := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha',abs_of_nonneg hb']

lemma crossClipPenaltyConvex (α : ℝ) (ha : 0<α) (ha1 : α<1) :
    ConvexOn ℝ univ (fun z : ℝ => (1-α)/(4*α)*(max (Real.sqrt (1+4*α*z^2)-α/(1-α)) 0)^2) := by
  have hc : ConvexOn ℝ univ (fun z : ℝ => Real.sqrt (1+4*α*z^2)-α/(1-α)) := by
    refine ⟨convex_univ,?_⟩
    intro z hz w hw a b ha hb hab
    have hh := (crossRootConvex α (by linarith)).2 hz hw ha hb hab
    simp only [smul_eq_mul] at hh ⊢
    have he : a*(α/(1-α))+b*(α/(1-α))=α/(1-α) := by rw [← add_mul,hab,one_mul]
    linarith
  have hz : ConvexOn ℝ univ (fun _ : ℝ => (0:ℝ)) := convexOn_const _ convex_univ
  have hm : ConvexOn ℝ univ (fun z : ℝ => max (Real.sqrt (1+4*α*z^2)-α/(1-α)) 0) := by
    exact hc.sup hz
  have hp := hm.pow (fun z hz => le_max_right _ _) 2
  exact ConvexOn.smul (by positivity : 0≤(1-α)/(4*α)) hp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem crossClip_convex (α : ℝ) (ha : 0<α) (ha1 : α<1) :
    Convex ℝ (crossClipProduct F α) := by
  let P := fun z : ℝ => (1-α)/(4*α)*(max (Real.sqrt (1+4*α*z^2)-α/(1-α)) 0)^2
  have hcv := crossClipPenaltyConvex α ha ha1
  have hnorm : ConvexOn ℝ univ (fun y : F => ‖y‖^2) := (convexOn_univ_norm (E:=F)).pow (fun y hy => norm_nonneg y) 2
  rintro ⟨z,y⟩ hp ⟨w,v⟩ hq a b ha' hb' hab
  have hp' : ‖y‖^2+P z≤crossMaxSq α := by
    change ‖y‖^2 ≤ crossMaxSq α-P z at hp
    linarith
  have hq' : ‖v‖^2+P w≤crossMaxSq α := by
    change ‖v‖^2 ≤ crossMaxSq α-P w at hq
    linarith
  have h₁ := hcv.2 (mem_univ z) (mem_univ w) ha' hb' hab
  have h₂ := hnorm.2 (mem_univ y) (mem_univ v) ha' hb' hab
  change ‖a • y+b • v‖^2≤crossMaxSq α-P (a*z+b*w)
  simp only [smul_eq_mul] at h₁
  change P (a*z+b*w)≤a*P z+b*P w at h₁
  change ‖a • y+b • v‖^2≤a*‖y‖^2+b*‖v‖^2 at h₂
  have hsum : a*crossMaxSq α+b*crossMaxSq α=crossMaxSq α := by rw [←add_mul,hab,one_mul]
  linarith [mul_le_mul_of_nonneg_left hp' ha',mul_le_mul_of_nonneg_left hq' hb']

lemma crossClipRadiusSq_ge (α z : ℝ) (ha : 0<α) (ha1 : α<1) :
    crossRadiusSq α z≤crossClipRadiusSq α z := by
  rw [crossover_radius_completed_square α z ha ha1,crossClipRadiusSq,crossMaxSq]
  let t := Real.sqrt (1+4*α*z^2)-α/(1-α)
  change 1/(4*α*(1-α))-(1-α)/(4*α)*t^2≤1/(4*α*(1-α))-(1-α)/(4*α)*(max t 0)^2
  have hh : (max t 0)^2≤t^2 := by
    by_cases h : 0≤t
    · simp [max_eq_left h]
    · simp [max_eq_right (by linarith : t≤0),sq_nonneg]
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤(1-α)/(4*α) by positivity)]

lemma crossClipRadiusSq_le_max (α z : ℝ) (ha : 0<α) (ha1 : α<1) :
    crossClipRadiusSq α z≤crossMaxSq α := by
  exact sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))

lemma crossOriginal_subset_clip (α : ℝ) (ha : 0<α) (ha1 : α<1) :
    crossOriginalProduct F α ⊆ crossClipProduct F α := fun p hp =>
  (show ‖p.2‖^2≤crossRadiusSq α p.1 from hp).trans (crossClipRadiusSq_ge α p.1 ha ha1)

lemma crossWaistEdge_pos (α : ℝ) (ha : 1/2<α) (ha1 : α<1) : 0<crossWaistEdge α := by
  have hα : 0<α := by linarith
  unfold crossWaistEdge
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))

lemma crossWaistEdge_eq (α : ℝ) (ha : 1/2<α) (ha1 : α<1) :
    1+4*α*(crossWaistEdge α)^2=(α/(1-α))^2 := by
  have hα : 0<α := by linarith
  rw [crossWaistEdge,Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
  field_simp [hα.ne',(sub_pos.mpr ha1).ne']
  ring

lemma crossClip_eq_outside (α z : ℝ) (ha : 1/2<α) (ha1 : α<1) (hz : crossWaistEdge α≤|z|) :
    crossClipRadiusSq α z=crossRadiusSq α z := by
  have hα : 0<α := by linarith
  have hh := pow_le_pow_left₀ (crossWaistEdge_pos α ha ha1).le hz 2
  rw [sq_abs] at hh
  have hd : (α/(1-α))^2≤1+4*α*z^2 := by
    rw [←crossWaistEdge_eq α ha ha1]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤4*α by positivity)]
  have hs : α/(1-α)≤Real.sqrt (1+4*α*z^2) := by
    rw [← Real.sqrt_sq (by positivity : 0≤α/(1-α))]
    exact Real.sqrt_le_sqrt hd
  rw [crossClipRadiusSq,max_eq_left (sub_nonneg.mpr hs),crossover_radius_completed_square α z hα ha1,crossMaxSq]

lemma crossRadiusSq_ge_one_inside (α z : ℝ) (ha : 1/2<α) (ha1 : α<1) (hz : |z|≤crossWaistEdge α) :
    1≤crossRadiusSq α z := by
  have hα : 0<α := by linarith
  have hb : 0<1-α := sub_pos.mpr ha1
  have hA : 1≤α/(1-α) := (le_div_iff₀ hb).mpr (by linarith)
  have hh := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at hh
  have hs : Real.sqrt (1+4*α*z^2)≤α/(1-α) := by
    rw [← Real.sqrt_sq (show 0≤α/(1-α) by positivity)]
    apply Real.sqrt_le_sqrt
    rw [← crossWaistEdge_eq α ha ha1]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤4*α by positivity)]
  have hs1 : 1≤Real.sqrt (1+4*α*z^2) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤1+4*α*z^2 by nlinarith [mul_nonneg hα.le (sq_nonneg z)])
  have hsq :
      (Real.sqrt (1+4*α*z^2)-α/(1-α))^2≤(1-α/(1-α))^2 := by
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr hs) (show α/(1-α)-Real.sqrt (1+4*α*z^2)≤α/(1-α)-1 by linarith) 2
    convert hh using 1 <;> ring
  have hzero : crossRadiusSq α 0=1 := by simp [crossRadiusSq]
  have hbase := crossover_radius_completed_square α 0 hα ha1
  rw [hzero] at hbase
  norm_num only [zero_pow, mul_zero, add_zero,Real.sqrt_one] at hbase
  rw [crossover_radius_completed_square α z hα ha1]
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0≤(1-α)/(4*α) by positivity)]

/-- The filled set differs from the original body only in a central
rectangular annulus, and has no points removed. -/
theorem crossClip_difference_subset (α : ℝ) (ha : 1/2<α) (ha1 : α<1) :
    crossOriginalProduct F α ∆ crossClipProduct F α ⊆
      Icc (-(crossWaistEdge α)) (crossWaistEdge α) ×ˢ
        (closedBall (0:F) (Real.sqrt (crossMaxSq α)) \ closedBall 0 1) := by
  have hα : 0<α := by linarith
  rintro ⟨z,y⟩ hp
  have hh := crossOriginal_subset_clip (F:=F) α hα ha1
  rcases hp with hp | hp
  · exact False.elim (hp.2 (hh hp.1))
  have hz : |z|≤crossWaistEdge α := by
    by_contra! h
    apply hp.2
    have hclip : ‖y‖^2≤crossClipRadiusSq α z := hp.1
    change ‖y‖^2≤crossRadiusSq α z
    rwa [crossClip_eq_outside α z ha ha1 h.le] at hclip
  have h1 := crossRadiusSq_ge_one_inside α z ha ha1 hz
  refine ⟨abs_le.mp hz,?_ ,?_⟩
  · rw [mem_closedBall,dist_zero_right,←sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt (by unfold crossMaxSq; positivity)]
    exact (show ‖y‖^2≤crossClipRadiusSq α z from hp.1).trans (crossClipRadiusSq_le_max α z hα ha1)
  · rw [mem_closedBall,dist_zero_right]
    intro h
    apply hp.2
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by simpa using h1)

end KiwiLean.S0006
