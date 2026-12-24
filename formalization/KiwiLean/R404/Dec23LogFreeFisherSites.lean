import KiwiLean.R404.Dec23LogFreeStripWindows
import KiwiLean.R404.Dec23LogFreeMaxArms
import KiwiLean.R404.Dec23OrdinaryStripGeometry
/-! Genuine ordinary Fisher geometry and all cardinal finite differences
belong to the same log-free small-tilt window as the adaptive arms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectangleCrossing BoardExposure RectPivotal
open scoped ENNReal Classical Topology

theorem log_free_fisher_sites {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(p:ℝ→Icc (0:ℝ) 1)
    (small:Tendsto (fun R:ℝ=>|2*(p R:ℝ)-1| *R^(91/96:ℝ)) atTop (𝓝 0)):
    ∃ K k c₀ b d₁ d₂ d₃ ε:ℝ,0≤K ∧ 0<k ∧ 0<c₀ ∧ 0<b ∧ b≤1 ∧ 0<d₁ ∧ 0<d₂ ∧ 0<d₃ ∧ 0<ε ∧
      ∀ᶠ R:ℝ in atTop, ε≤(p R:ℝ) ∧ ε≤1-(p R:ℝ) ∧ ∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤R→
        FisherPublishedInputs s 80 (p R) K k c₀ b d₁ d₂ d₃:=by
  obtain ⟨e,k,K,ep,kp,Kp,arm⟩:=log_free_translated_arms cp lim
  obtain ⟨f,q,fp,qp,W⟩:=log_free_two_color_strip_windows cp lim
  have q1:q≤1:=((W 1 (by decide) critical (by norm_num [critical];exact fp.le)).1.lower 1 (by decide) le_rfl).trans measureReal_le_one
  let a:=q^201
  have ap:0<a:=pow_pos qp _
  have a1:a≤1:=pow_le_one₀ qp.le q1
  refine ⟨K,k,a^4,a,a^4,a^4,a,1/4,Kp.le,kp,pow_pos ap _,ap,a1,pow_pos ap _,pow_pos ap _,ap,by norm_num,?_⟩
  have cutoff:=lt_min (lt_min ep fp) (by norm_num:(0:ℝ)<1/2)
  filter_upwards [eventually_ge_atTop (1:ℝ),small.eventually (eventually_lt_nhds cutoff)] with R r1 good
  let u:=|2*(p R:ℝ)-1|
  have down(n:ℕ)(bound:(n:ℝ)≤R):u*(n:ℝ)^(91/96:ℝ)≤min (min e f) (1/2):=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) bound (by norm_num : (0:ℝ)≤91/96)) (abs_nonneg _)).trans good.le
  have bias:u≤1/2:=by
    have d:=down 1 (by simpa only [Nat.cast_one] using r1)
    simpa only [Nat.cast_one,Real.one_rpow,mul_one] using d.trans (min_le_right _ _)
  obtain ⟨lo,hi⟩:=abs_le.mp bias
  refine ⟨by linarith only [lo],by linarith only [hi],?_⟩
  intro s sp room
  have bound:(s:ℝ)≤R:=(by exact_mod_cast (show s≤4*s by omega) : (s:ℝ)≤((4*s:ℕ):ℝ)).trans room
  obtain ⟨red,black⟩:=W s sp (p R) (((down s bound).trans (min_le_left _ _)).trans (min_le_right _ _))
  have base(n:ℕ)(np:0<n)(ran:n≤4*s):=
    arm n np (p R) (((down n ((show (n:ℝ)≤((4*s:ℕ):ℝ) by exact_mod_cast ran).trans room)).trans (min_le_left _ _)).trans (min_le_left _ _)) 0
  apply fisher_from_true_strips (J:=100) _ _ red black sp (by omega) (by decide) (by decide) (by omega)
  · intro l lp ls;rw [←origin_fullPlaneArm_eq_radius lp];exact (base l lp ls).2
  · intro l lp ls;rw [←origin_fullPlaneArm_eq_radius lp];exact (base l lp ls).1


#print axioms log_free_fisher_sites
end KiwiLean.R404.Triangular.RecordCross
