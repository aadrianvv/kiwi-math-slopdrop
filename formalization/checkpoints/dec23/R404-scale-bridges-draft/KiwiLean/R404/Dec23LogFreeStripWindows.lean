import KiwiLean.R404.Dec23SideSusceptibility
/-! Genuine moving RSW in the log-free scale-zero window, for BOTH site
colors and all smaller scales on the actual triangular board. This uses
only the critical one-arm limit and the unconditional true critical strip
bound, not any near-critical separation or clock input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem strip_hellinger_from_disk {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃C:ℝ,0<C ∧ ∀s:ℕ,1≤s→∀p:Icc (0:ℝ) 1, |2*(p:ℝ)-1|≤1/2 →
      let X:=horizontalRect 0 0 (803*s) s
      |sqrt ((siteLaw p).real X)-sqrt ((siteLaw critical).real X)|≤C*(|2*(p:ℝ)-1| *(s:ℝ)^(91/96:ℝ)):=by
  obtain ⟨K,_k,kp,_bp,arms⟩:=critical_box_arms_from_disk_limit cp lim
  obtain ⟨M,mp,sus⟩:=side_susceptibility kp (fun r rp=>(arms r rp).2)
  refine ⟨sqrt (2*M),Real.sqrt_pos.mpr (by positivity),?_⟩
  intro s s1 p small X
  have H:=hellinger (across (803*s) s) p small
  dsimp only at H
  rw [across_eq] at H
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (mul_pos (by norm_num) mp).le,mul_pow,sq_abs,←Real.rpow_mul_natCast (Nat.cast_nonneg s)]
  have scale:((91/96:ℝ)*↑(2:ℕ))=volumeExponent:=by norm_num [volumeExponent]
  rw [scale]
  exact H.trans ((mul_le_mul_of_nonneg_left (sus s s1) (by positivity)).trans_eq (by ring))

theorem log_free_two_color_strip_windows {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃e q:ℝ,0<e ∧ 0<q ∧ ∀m:ℕ,1≤m→∀p:Icc (0:ℝ) 1,|2*(p:ℝ)-1| *(m:ℝ)^(91/96:ℝ)≤e →
      RectPivotal.StripWindow p q m ∧ RectPivotal.StripWindow (unitInterval.symm p) q m:=by
  obtain ⟨C,Cp,H⟩:=strip_hellinger_from_disk cp lim
  obtain ⟨v,vp,fair⟩:=record_full_strip_bound
  let e:=min (1/2:ℝ) (sqrt v/(2*C))
  have ep:0<e:=lt_min (by norm_num) (div_pos (sqrt_pos.mpr vp) (by positivity))
  have q:0<v/4:=by positivity
  have one (m:ℕ)(hm:1≤m)(p:Icc (0:ℝ) 1)(small:|2*(p:ℝ)-1| *(m:ℝ)^(91/96:ℝ)≤e):RectPivotal.StripWindow p (v/4) m:=by
    refine ⟨q,?_⟩
    intro s sp sm
    have ms:1≤(m:ℝ)^(91/96:ℝ):=Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
    have bias:|2*(p:ℝ)-1|≤1/2:=(le_mul_of_one_le_right (abs_nonneg _) ms).trans (small.trans (min_le_left _ _))
    have win:|2*(p:ℝ)-1| *(s:ℝ)^(91/96:ℝ)≤e:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast sm) (by norm_num : (0:ℝ)≤91/96)) (abs_nonneg _)).trans small
    let X:=horizontalRect 0 0 (803*s) s
    have err:=abs_le.mp (H s sp p bias)
    have f: sqrt v≤sqrt ((siteLaw critical).real X):=Real.sqrt_le_sqrt (fair s sp)
    have pay:C*(|2*(p:ℝ)-1| *(s:ℝ)^(91/96:ℝ))≤sqrt v/2:=by
      have hh:=(le_div_iff₀ (mul_pos (by norm_num:(0:ℝ)<2) Cp)).mp (win.trans (min_le_right _ _))
      linarith
    have lower:sqrt v/2≤sqrt ((siteLaw p).real X):=by linarith only [f,err.1,pay]
    have squared:=(sq_le_sq₀ (div_nonneg (sqrt_nonneg v) (by norm_num)) (sqrt_nonneg _)).mpr lower
    rw [Real.sq_sqrt (show 0≤(siteLaw p).real X from measureReal_nonneg)] at squared
    nlinarith only [squared,Real.sq_sqrt vp.le]
  refine ⟨e,v/4,ep,q,?_⟩
  intro m hm p small
  refine ⟨one m hm p small,one m hm _ ?_⟩
  change |2*(1-(p:ℝ))-1| *(m:ℝ)^(91/96:ℝ)≤e
  rwa [show 2*(1-(p:ℝ))-1= -(2*(p:ℝ)-1) by ring,abs_neg]

#print axioms strip_hellinger_from_disk
#print axioms log_free_two_color_strip_windows
end KiwiLean.R404.Triangular.BoardExposure