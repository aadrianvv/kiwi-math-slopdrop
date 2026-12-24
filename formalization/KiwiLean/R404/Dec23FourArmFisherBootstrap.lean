import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.TriangularFourInduction
import KiwiLean.R404.TriangularRectPivotalUpper

/-! A single uncoloured-order four-box power estimate, on the ordinary
intermediate parameters, is enough for the *two-sided* near-critical
one-arm law at every microscopic integer radius and the actual two-colour
rectangle Russo input. No near-critical arm lower bound, triple-path
probability, RSW or macroscopic limit is an assumption of this bootstrap.
The cost in `small` is a scalar and is made small by a fixed fractional
radius in any compact near-critical parameter window. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Pivotal
open KiwiLean.R398.Arm

private theorem flip_inside_span {p u : Icc (0:ℝ) 1} (hu : (u:ℝ)∈paramSpan p) :
    (unitInterval.symm u:ℝ)∈paramSpan (unitInterval.symm p) := by
  change 1-(u:ℝ)∈Ioo (min (1/2) (1-(p:ℝ))) (max (1/2) (1-(p:ℝ)))
  change (u:ℝ)∈Ioo (min (1/2) (p:ℝ)) (max (1/2) (p:ℝ)) at hu
  rcases le_total (p:ℝ) (1/2) with le|le
  · rw [min_eq_right le,max_eq_left le] at hu
    rw [min_eq_left (by linarith : 1/2≤1-(p:ℝ)),max_eq_right (by linarith : 1/2≤1-(p:ℝ))]
    exact ⟨by linarith only [hu.2],by linarith only [hu.1]⟩
  · rw [min_eq_left le,max_eq_right le] at hu
    rw [min_eq_right (by linarith : 1-(p:ℝ)≤1/2),max_eq_left (by linarith : 1-(p:ℝ)≤1/2)]
    exact ⟨by linarith only [hu.2],by linarith only [hu.1]⟩

/-- The flipped three-arm bound uses change of measure, not a tacit
alternation assumption about the arm colors. -/
theorem FourReady.rectangle {p q u : Icc (0:ℝ) 1} {r K M D : ℝ} {L:ℕ}
    (h:FourReady p r K M D) (env:CriticalEnvelope M D) (hK:1≤K)
    (close:|(q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|)
    (hu:(u:ℝ)∈paramSpan q) (size:(L:ℝ)≤2*r) :
    RectPivotal.RectArmPower u L (tripleCoeff M D K) := by
  have pos := hK.trans (tripleCoeff_ge hK M D)
  have white := h.multi env hK close u hu
  have black := h.multi env hK (show |(unitInterval.symm q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)| by rwa [reflected_radius]) (unitInterval.symm u) (flip_inside_span hu)
  refine ⟨pos,fun x t ht st=>white.four x t ht ((Nat.cast_le.mpr st).trans size),
    fun x s t hs st hi=>white.three x s t hs st ((Nat.cast_le.mpr hi).trans size),?_⟩
  intro x s t hs st hi
  have me := (reads_threeAnnulus x s t).asColors.measurableSet ((finite_boxAround x t).subset inter_subset_left)
  have eq := (measurePreserving_flipColors u).measureReal_preimage me.nullMeasurableSet
  exact eq.trans_le (black.three x s t hs st ((Nat.cast_le.mpr hi).trans size))

/-- Uniform-in-radius absolute perturbation from criticality. The bound is
at the *actual* radius x, stronger than just testing x=bR for fixed b. -/
theorem FourReady.scaled_disk_error {p q : Icc (0:ℝ) 1} {r K M D x : ℝ}
    (h:FourReady p r K M D) (env:CriticalEnvelope M D) (hK:1≤K)
    (close:|(q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|)
    (xlarge:65536≤x) (size:x≤r) :
    |x^armExponent*euclideanArmProb q x-x^armExponent*diskProb x|
      ≤ |(p:ℝ)-(critical:ℝ)| *(pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))*r^(3/4:ℝ)) := by
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have xp:0<x := by linarith
  have Vk:1≤V:=hK.trans (tripleCoeff_ge hK M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans Vk).trans (completeCoeff_ge _ _ _))
  have raw : |euclideanArmProb q x-euclideanArmProb critical x| ≤ |(q:ℝ)-(critical:ℝ)| *(B*x^(3/4-armExponent)) := by
    apply euclideanArm_pivotal_bound_abs xp critical q
    intro u hu
    have cl:|(u:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)| := (closer ⟨hu.1.le,hu.2.le⟩).trans close
    obtain ⟨lo,hi⟩ := moderate (cl.trans h.range) (show (u:ℝ)∈closedSpan u from ⟨min_le_right _ _,le_max_right _ _⟩)
    have half:halfArm u x M := by
      intro y yp lim
      exact h.point env hK y yp (by linarith only [lim,size,yp]) u cl
    exact (env.armPower Vk lo hi ((h.multi env hK close u hu).mono size) half).pivotal_sum xlarge
  calc
    _ = |euclideanArmProb q x-euclideanArmProb critical x| *x^armExponent := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg xp.le _),criticalArmProb_eq,mul_comm]
    _ ≤ |(q:ℝ)-(critical:ℝ)| *(B*x^(3/4-armExponent))*x^armExponent :=
      mul_le_mul_of_nonneg_right raw (Real.rpow_nonneg xp.le _)
    _ = |(q:ℝ)-(critical:ℝ)| *(B*x^(3/4:ℝ)) := by
      rw [mul_assoc,mul_assoc,←Real.rpow_add xp,sub_add_cancel]
    _ ≤ _ := mul_le_mul close (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow xp.le size (by norm_num)) B0)
      (mul_nonneg B0 (Real.rpow_nonneg xp.le _)) (abs_nonneg _)

/-- The amplitude is bounded *below* uniformly for all positive box scales
up to a fixed fraction. Monotonicity transfers the asymptotic disk lower
bound at dL even when L is small. -/
theorem near_box_arms_all_integer_scales {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) {M D K:ℝ}
    (env:CriticalEnvelope M D) (hK:1≤K):
    ∃ d k U:ℝ, 2≤d ∧ 0<k ∧ 0<U ∧ ∀ {p:Icc (0:ℝ) 1} {r:ℝ}
      (_ready:FourReady p r K M D), |(p:ℝ)-(critical:ℝ)| *
        (pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))*r^(3/4:ℝ))≤c/4 →
      ∀L:ℕ,0<L→d*(L:ℝ)≤r →
        k*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ∧
        (siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ≤ U*(L:ℝ)^(-armExponent) := by
  obtain ⟨r₀,good⟩:=eventually_atTop.mp (lim.eventually (eventually_gt_nhds (show c/2<c by linarith)))
  let d:ℝ:=max 65536 r₀
  have d0:65536≤d:=le_max_left _ _
  have dp:0<d:=by linarith
  have d2:2≤d:=by linarith
  have M0:0<M+1:=by linarith only [env.big,Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<65536) armExponent]
  refine ⟨d,(c/4)*d^(-armExponent),(M+1)*2^armExponent,d2,by positivity,by positivity,?_⟩
  intro p r h small L hp room
  have Lp:0<(L:ℝ):=by exact_mod_cast hp
  have L1:1≤(L:ℝ):=by exact_mod_cast hp
  have bigger:d≤d*(L:ℝ):=le_mul_of_one_le_right dp.le L1
  obtain ⟨sand1,sand2⟩:=box_arm_sandwich p hp
  have cmp:= (h.scaled_disk_error env hK (q:=p) le_rfl (d0.trans bigger) room).trans small
  have lim' := good (d*L) ((le_max_right _ _).trans bigger)
  have low:(c/4)*(d*(L:ℝ))^(-armExponent)≤euclideanArmProb p (d*L):=by
    rw [Real.rpow_neg (mul_pos dp Lp).le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos dp Lp) _),mul_comm (euclideanArmProb _ _)]
    linarith only [(abs_le.mp cmp).1,lim']
  rw [Real.mul_rpow dp.le Lp.le,←mul_assoc] at low
  have sc:2*(L:ℝ)≤d*L:=mul_le_mul_of_nonneg_right d2 Lp.le
  have mono:euclideanArmProb p (d*L)≤euclideanArmProb p (2*L):=
    measureReal_mono (fun _ ⟨x,hx,far⟩=>⟨x,hx,sc.trans far⟩)
  refine ⟨low.trans (mono.trans sand1),?_⟩
  have bound:=h.point env hK ((L:ℝ)/2) (half_pos Lp) (by linarith only [sc,room,Lp]) p le_rfl
  have hi:euclideanArmProb p ((L:ℝ)/2)≤(M+1)*((L:ℝ)/2)^(-armExponent):=by
    rw [Real.rpow_neg (half_pos Lp).le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (half_pos Lp) _),mul_comm]
    exact bound
  refine sand2.trans (hi.trans_eq ?_)
  rw [Real.div_rpow Lp.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
  ring

#print axioms FourReady.rectangle
#print axioms FourReady.scaled_disk_error
#print axioms near_box_arms_all_integer_scales
end KiwiLean.R404.Triangular.Pivotal
