import KiwiLean.R404.Dec23UniformFisherWindow
import KiwiLean.R404.Dec23PositiveGeometry

/-! From raw four-box power to the positive record supplier. The
three-arm inputs in both colours come from the macroscopic one-arm law
already proved by two-direction physical gluing, not from a new assumed
annular exponent. In particular every intermediate parameter at full
reference scale is admissible, even if the earlier Russo radius is tiny. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

private theorem halfArm_of_box_upper {p:Icc (0:ℝ) 1} {r U M:ℝ} (Up:0≤U) (Mbig:(4:ℝ)^armExponent≤M)
    (KU:U*(4:ℝ)^armExponent≤M)
    (upper:∀L:ℕ,0<L→(L:ℝ)≤r→(siteLaw p).real (fullPlaneArm 0 L)≤U*(L:ℝ)^(-armExponent)):
    halfArm p r M:=by
  intro x xp s
  have ae:0≤armExponent:=by norm_num [armExponent]
  by_cases small:x≤4
  · exact ((mul_le_of_le_one_right (Real.rpow_nonneg xp.le _) (show euclideanArmProb p x≤1 from measureReal_le_one)).trans
      ((Real.rpow_le_rpow xp.le small ae).trans Mbig)).trans (by linarith)
  let L:=⌊x/2⌋₊
  have Lp:0<L:=lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by linarith only [not_le.mp small] : (1:ℝ)≤x/2))
  have lpos:0<(L:ℝ):=by exact_mod_cast Lp
  have low : (L:ℝ)≤x/2:=Nat.floor_le (by positivity)
  have high : x/2<(L:ℝ)+1:=Nat.lt_floor_add_one _
  have xL:x≤4*(L:ℝ):=by linarith only [not_le.mp small,high]
  have subset:{ω|EuclideanArm x ω}⊆ {ω|EuclideanArm (2*(L:ℝ)) ω}:=by
    rintro ω ⟨z,hz,far⟩
    exact ⟨z,hz,by linarith only [far,low]⟩
  have prob:euclideanArmProb p x≤U*(L:ℝ)^(-armExponent):=by
    apply ((measureReal_mono (μ:=siteLaw p) subset (measure_ne_top _ _)).trans (box_arm_sandwich p Lp).1).trans
    rw [←origin_fullPlaneArm_eq_radius Lp]
    exact upper L Lp (by linarith only [low,s,xp])
  have gain:=mul_le_mul (Real.rpow_le_rpow xp.le xL ae) prob measureReal_nonneg (Real.rpow_nonneg (by positivity) _)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) lpos.le] at gain
  have eq:(4:ℝ)^armExponent*(L:ℝ)^armExponent*(U*(L:ℝ)^(-armExponent))=U*(4:ℝ)^armExponent:=by
    rw [Real.rpow_neg lpos.le]
    field_simp [(Real.rpow_pos_of_pos lpos armExponent).ne']
  exact (gain.trans_eq eq).trans (KU.trans (by linarith))

private theorem rectangle_of_four_and_half {p:Icc (0:ℝ) 1} {r M D K:ℝ} (env:CriticalEnvelope M D) (K1:1≤K)
    (four:FourPower p r K) (white:halfArm p r M) (black:halfArm (unitInterval.symm p) r M)
    {L:ℕ} (size:(L:ℝ)≤2*r):RectArmPower p L (tripleCoeff M D K):=by
  have W:=four.toMulti env K1 white black
  have B:=four.flip.toMulti env K1 black (by simpa only [dual_dual] using white)
  refine ⟨K1.trans (tripleCoeff_ge K1 M D),fun x t ht st=>W.four x t ht ((Nat.cast_le.mpr st).trans size),
    fun x s t hs st hi=>W.three x s t hs st ((Nat.cast_le.mpr hi).trans size),?_⟩
  intro x s t hs st hi
  have me := (reads_threeAnnulus x s t).asColors.measurableSet ((finite_boxAround x t).subset inter_subset_left)
  exact ((measurePreserving_flipColors p).measureReal_preimage me.nullMeasurableSet).trans_le
    (B.three x s t hs st ((Nat.cast_le.mpr hi).trans size))

/-- Full-reference-scale actual rectangle arms, uniformly for *every*
near-critical p, not merely strictly between critical and one chosen p. -/
theorem uniform_full_rect_arms_from_limit {c Λ K:ℝ} (hc:0<c) (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (envelope:∃M D:ℝ,Pivotal.CriticalEnvelope M D)
    (Λ0:0≤Λ) (K1:1≤K) (raw:UniformFourBoxWindow Λ K):
    ∃A:ℝ,1≤A ∧ ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
      RectArmPower p ⌊R⌋₊ A:=by
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_disk_limit_and_four hc lim envelope Λ0 K1 (show (0:ℝ)<1 by norm_num) raw
  obtain ⟨M,D,env⟩:=envelope
  let M':=max M (max ((4:ℝ)^armExponent) (U*(4:ℝ)^armExponent))
  have Mle:M≤M':=le_max_left _ _
  have E:CriticalEnvelope M' D:=⟨env.big.trans Mle,env.pos,fun x xp=>(env.prior x xp).trans Mle,env.cost⟩
  refine ⟨tripleCoeff M' D K,K1.trans (tripleCoeff_ge K1 M' D),?_⟩
  filter_upwards [raw,G.laws,eventually_gt_atTop (0:ℝ)] with R four laws Rp p near
  have half (u:Icc (0:ℝ) 1) (h:|(u:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))) : halfArm u R M':=by
    apply halfArm_of_box_upper G.upper_pos.le ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    intro L hL bound
    exact ((laws u h).2.2 0 L hL (by simpa only [one_mul] using bound)).2
  exact rectangle_of_four_and_half E K1 (four p near) (half _ near) (half _ (by rwa [reflected_radius]))
    ((Nat.floor_le Rp.le).trans (by linarith only [Rp]))

/-- The nonzero-density/positive-record conclusion of §8-9 is now reduced
to the same four-arm estimate as the Fourier control. No cluster-mass or
positive-atom input is assumed. -/
theorem uniform_full_rect_arms {c η Λ K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Λ0:0≤Λ) (K1:1≤K) (raw:UniformFourBoxWindow Λ K):
    ∃A:ℝ,1≤A ∧ ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
      RectArmPower p ⌊R⌋₊ A:=
  uniform_full_rect_arms_from_limit hc (disk.limit hη) (criticalEnvelope_of_disk hc hη disk) Λ0 K1 raw

theorem positive_records_from_limit_and_four {c K:ℝ} (hc:0<c) (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (envelope:∃M D:ℝ,Pivotal.CriticalEnvelope M D)
    (K1:1≤K) (raw:UniformFourBoxWindow 1 K):PositiveRecordInputs:=by
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_disk_limit_and_four hc lim envelope (show (0:ℝ)≤1 by norm_num) K1 (show (0:ℝ)<3 by norm_num) raw
  obtain ⟨M,M1,rect⟩:=uniform_full_rect_arms_from_limit hc lim envelope (by norm_num) K1 raw
  obtain ⟨R₀,H⟩:=eventually_atTop.mp (G.laws.and rect)
  let l₀:=max 1 ⌈R₀⌉₊
  have lf {l:ℕ} (hl:l₀≤l): R₀≤(l:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 1 ⌈R₀⌉₊).trans hl))
  have close {l:ℕ} {p:Icc (0:ℝ) 1} (hl:l₀≤l) (h:|(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1):
      |(p:ℝ)-(critical:ℝ)|≤1*(l:ℝ)^(-(3/4:ℝ)):=by
    have lp:0<(l:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hl))
    simpa [Real.rpow_neg lp.le,one_div] using ((le_div_iff₀ (Real.rpow_pos_of_pos lp (3/4:ℝ))).mpr h)
  have mid {p u:Icc (0:ℝ) 1} (h:(u:ℝ)∈betweenCritical p):|(u:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|:=by
    have hu:(u:ℝ)∈paramSpan p:=by
      simpa only [paramSpan,betweenCritical,show (critical:ℝ)=1/2 from rfl,min_comm (p:ℝ),max_comm (p:ℝ)] using h
    exact closer ⟨hu.1.le,hu.2.le⟩
  apply positiveRecordInputs_of_two_color_arms G.lower_pos G.upper_pos.le M1 l₀
  · intro l p hl h u hu
    have h' := close hl h
    have closeU:|(u:ℝ)-(critical:ℝ)|≤1*(l:ℝ)^(-(3/4:ℝ)):=by
      rcases hu with hu|hu
      · exact (mid hu).trans h'
      exact (mid hu).trans ((reflected_radius p).le.trans h')
    simpa only [Nat.floor_natCast] using (H l (lf hl)).2 u closeU
  · intro l p hl h z L hp bound
    exact (((H l (lf hl)).1 p (close hl h)).2.2 z L hp (by exact_mod_cast bound)).2
  · intro l p hl h z L hp bound
    exact (((H l (lf hl)).1 p (close hl h)).2.2 z L hp (by exact_mod_cast bound)).1

theorem positive_records_from_uniform_four_boxes {c η K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow 1 K):PositiveRecordInputs:=
  positive_records_from_limit_and_four hc (disk.limit hη) (criticalEnvelope_of_disk hc hη disk) K1 raw

#print axioms uniform_full_rect_arms
#print axioms positive_records_from_uniform_four_boxes
end KiwiLean.R404.Triangular
