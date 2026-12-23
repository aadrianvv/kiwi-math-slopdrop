# S0002 geometric bridge and negative trial continuation

Work-in-progress exact source archive. RectifiableLoop, ActualPathUpper, TrialVariableJet were strictly verified; all other source in this packet pending checking.

## KiwiLean/S0002/RectifiableLoop.lean
```lean
import KiwiLean.S0002.AntipodalExtension
import KiwiLean.S0002.ArclengthSpeed
import KiwiLean.S0002.RectifiableArclength
import KiwiLean.S0002.RadialPullback

/-! Every rectifiable antipodal half-path on the round sphere has a genuine
constant-round-speed, globally antiperiodic doubled parametrization.
All physical image variations for which antipodes are an isometry are
preserved exactly, even if the input half-path makes pauses. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory _root_.KiwiLean.S0002.Pullback
open scoped ENNReal NNReal
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [PseudoEMetricSpace Y]

theorem rectifiable_loop {a b : ℝ} (hab : a≤b) (f : ℝ→E) (fc : ContinuousOn f (Icc a b))
    (fb : BoundedVariationOn f (Icc a b)) (unit : ∀t∈Icc a b,‖f t‖=1) (anti : f b= -f a) :
    ∃ c : RoundSpeedLoop E, ∀(P : E→Y), (∀x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y)) →
      eVariationOn (P ∘ c.curve) (Icc 0 (2*π))=2*eVariationOn (P∘f) (Icc a b) := by
  obtain ⟨z⟩ := exists_factor hab f fc fb
  have A : a∈Icc a b := left_mem_Icc.mpr hab
  have B : b∈Icc a b := right_mem_Icc.mpr hab
  let L := clock f a b b
  have ca : clock f a b a=0 := variationOnFromTo.self ..
  have apos : 0<L := by
    have d := dist_le_clock hab fb A B
    have pos : 0<dist (f a) (f b) := by
      rw [anti,dist_eq_norm,sub_neg_eq_add,←two_smul ℝ,norm_smul,unit a A,mul_one];norm_num
    have mono := z.monotone A B hab
    rw [ca] at d mono
    change 0≤L at mono
    change dist (f a) (f b) ≤ dist (0:ℝ) L at d
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg mono] at d
    exact pos.trans_le d
  let k := L/π
  have kp : 0<k := div_pos apos pi_pos
  let K : ℝ≥0 := ⟨k,kp.le⟩
  let σ (t : ℝ) := k*t
  have m : MonotoneOn σ (Icc 0 π) := fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h kp.le
  have s0 : σ 0=0 := mul_zero _
  have sπ : σ π=L := div_mul_cancel₀ _ pi_ne_zero
  have im : σ '' Icc 0 π=Icc 0 L := by
    rw [(show ContinuousOn σ (Icc 0 π) by unfold σ;fun_prop).image_Icc_of_monotoneOn pi_pos.le m,s0,sπ]
  have ins {t : ℝ} (ht : t∈Icc 0 π) : σ t∈Icc 0 L := by rw [←im];exact mem_image_of_mem σ ht
  let h := z.curve∘σ
  have h0 : h 0=f a := by
    have q := z.factor A;change z.curve (clock f a b a)=_ at q
    simpa [h,s0,ca] using q
  have hπ : h π=f b := by change z.curve (σ π)=_;rw [sπ];exact z.factor B
  have ha : h π= -h 0 := by rw [hπ,h0,anti]
  have h1 (t : ℝ) (ht : t∈Icc 0 π) : ‖h t‖=1 := by
    have T := ins ht
    rw [←z.image] at T
    obtain ⟨x,hx,hx'⟩ := T
    change ‖z.curve (σ t)‖=1
    rw [←hx',show z.curve (clock f a b x)=f x from z.factor hx,unit x hx]
  have lip : LipschitzOnWith K h (Icc 0 π) := by
    rw [lipschitzOnWith_iff_dist_le_mul];intro x hx y hy
    have M := z.lip.dist_le_mul (σ x) (ins hx) (σ y) (ins hy)
    have kcoe : (K:ℝ)=k := rfl
    rw [kcoe]
    change dist (z.curve (σ x)) (z.curve (σ y))≤k*dist x y
    calc
      _ ≤ dist (σ x) (σ y) := by simpa only [NNReal.coe_one,one_mul] using M
      _ = k*dist x y := by rw [Real.dist_eq,Real.dist_eq]; dsimp [σ]; rw [←mul_sub,abs_mul,abs_of_pos kp]
  let w := alternating pi_pos h
  have lip' : LipschitzOnWith K w (Icc 0 (2*π)) := alternating_lip pi_pos h ha lip
  have both (P : E→Y) (ev : ∀x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y)) :
      eVariationOn (P∘w) (Icc 0 (2*π))=2*eVariationOn (P∘f) (Icc a b) := by
    rw [alternating_variation pi_pos h ha P ev,z.all_image_lengths P]
    change 2*eVariationOn ((P∘z.curve)∘σ) (Icc 0 π)=_
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ m,im]
  have hl : eVariationOn w (Icc 0 (2*π))=ENNReal.ofReal ((K:ℝ)*(2*π-0)) := by
    have V := alternating_variation pi_pos h ha (id : E→E) (fun x y ↦ by simp)
    change eVariationOn w (Icc 0 (2*π))=2*eVariationOn (z.curve∘σ) (Icc 0 π) at V
    rw [V,eVariationOn.comp_eq_of_monotoneOn _ _ m,im,z.variation]
    change (2:ℝ≥0∞)*ENNReal.ofReal L=ENNReal.ofReal (k*(2*π-0))
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    have T : k*π=L := sπ
    linarith only [T]
  have sp := speed_of_length (by positivity : 0≤2*π) lip' hl
  refine ⟨⟨w,?_,alternating_anti pi_pos h,alternating_unit pi_pos h h1,k,kp,sp⟩,both⟩
  exact (show LipschitzOnWith K w (uIcc 0 (2*π)) by rwa [uIcc_of_le (by positivity)]).absolutelyContinuousOnInterval

#print axioms rectifiable_loop
end
end KiwiLean.S0002.Arclength

```

## KiwiLean/S0002/ActualPathLower.lean
```lean
import KiwiLean.S0002.GaugeMetric
import KiwiLean.S0002.RectifiableLoop
import KiwiLean.S0002.PhysicalMetricLength

/-! Transfer an induced-length bound on all constant-round-speed paths to
ALL continuous rectifiable antipodal paths on the genuine norm sphere. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory NormedSpace
open _root_.KiwiLean.S0002.Pullback GaugeMetric
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actual_doubled_path_lower (N : AddGroupNorm E) (F : E→ℝ) (ε : ℝ)
    (hF : ContDiff ℝ 1 F) (even : ∀ x,F (-x)=F x) (eqN : ∀ x,N x=Pullback.gauge F ε x)
    (hom : ∀ r : ℝ,0<r →∀ x : E,N (r • x)=r*N x) (nc : Continuous (N : E→ℝ))
    {κ : ℝ≥0} (low : ∀ x : E,‖x‖≤κ*N x) {r : ℝ} (hr : 0<r)
    (rad : ∀ x : E,N x=1 → r≤‖x‖)
    (inverse : ∀ x : E,N x=1 → radial F ε (normalize x)=x)
    {lower : ℝ} (bound : ∀ c : RoundSpeedLoop E,lower ≤ inducedLength F ε c)
    {a b : ℝ} (hab : a≤b) (w : ℝ→Space N) (wc : ContinuousOn w (Icc a b))
    (wb : BoundedVariationOn w (Icc a b))
    (wu : ∀t∈Icc a b,N (toRound N (w t))=1) (wa : w b= -w a) :
    lower≤2*(eVariationOn w (Icc a b)).toReal := by
  let u := fun t ↦ normalize (toRound N (w t))
  obtain ⟨uc,ub,uu⟩ := round_projection low hr rad wc wb wu
  have ua : u b= -u a := by
    change normalize (toRound N (w b)) = -normalize (toRound N (w a))
    rw [wa,show toRound N (-w a)= -toRound N (w a) by rfl,normalize_neg]
  obtain ⟨c,H⟩ := rectifiable_loop hab u uc ub uu ua
  let P := toPhysical N ∘ radial F ε
  have Pe : ∀ x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y) := by
    intro x y
    have E (z : E) : P (-z)= -P z := by
      change toPhysical N (radial F ε (-z))= -toPhysical N (radial F ε z)
      simp [radial,even,smul_neg,toPhysical]
    rw [E,E,edist_dist,edist_dist,dist_neg_neg]
  have Puw : EqOn (P ∘ u) w (Icc a b) := by
    intro t ht
    change toPhysical N (radial F ε (normalize (toRound N (w t))))=w t
    rw [inverse _ (wu t ht),toPhysical_toRound]
  have V := H P Pe
  rw [eVariationOn.congr Puw] at V
  have V0 : eVariationOn (P ∘ c.curve) (Icc 0 (2*π))≠⊤ := by
    rw [V]; exact ENNReal.mul_ne_top (by norm_num) wb
  have bv : BoundedVariationOn (toPhysical N ∘ (fun t ↦ radial F ε (c.curve t))) (Icc 0 (2*π)) := V0
  let v := fun t ↦ radial F ε (c.curve t)
  have dv : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)),DifferentiableAt ℝ v t := by
    filter_upwards [c.speed_ae] with t ht
    have nz : deriv c.curve t≠0 := by intro h; rw [h,norm_zero] at ht; exact c.pos.ne ht
    exact (((((hF.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt _ (differentiableAt_of_deriv_ne_zero nz).hasDerivAt).const_mul ε).exp.smul (differentiableAt_of_deriv_ne_zero nz).hasDerivAt).differentiableAt
  have B := physical_variation_ge_integral (P:=toPhysical N) (by positivity : 0≤2*π) nc (fun _ => apply_nonneg _ _) hom (physical_dist N) dv bv
  have B' : inducedLength F ε c ≤ (eVariationOn (P ∘ c.curve) (Icc 0 (2*π))).toReal := by
    unfold inducedLength
    simpa only [eqN] using B
  rw [V,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at B'
  exact (bound c).trans B'

#print axioms actual_doubled_path_lower
end
end KiwiLean.S0002.Arclength

```

## KiwiLean/S0002/ActualPathUpper.lean
```lean
import KiwiLean.S0002.GaugeLengthUpper
import KiwiLean.S0002.RoundLoopLipschitz
import KiwiLean.S0002.AntipodalExtension

/-! Opposite direction: each actual round-speed loop produces a physical
antipodal half-path, with doubled variation no larger than its actual
induced integral. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory NormedSpace Metric
open _root_.KiwiLean.S0002.Pullback GaugeMetric
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actual_loop_upper (N : AddGroupNorm E) (F : E→ℝ) (ε : ℝ)
    (hF : ContDiff ℝ 1 F) (even : ∀ x,F (-x)=F x) (eqN : ∀ x,N x=Pullback.gauge F ε x)
    (hom : ∀ r : ℝ,∀ x : E,N (r • x)=|r| * N x)
    {K : ℝ≥0} (up : ∀ x : E,N x≤K*‖x‖)
    (unit : ∀ x : E,‖x‖=1→N (radial F ε x)=1)
    (c : RoundSpeedLoop E) :
    ∃ w : ℝ→Space N, ContinuousOn w (Icc 0 π) ∧ BoundedVariationOn w (Icc 0 π) ∧
      (∀t∈Icc 0 π,N (toRound N (w t))=1) ∧ w π = -w 0 ∧
      2*(eVariationOn w (Icc 0 π)).toReal ≤ inducedLength F ε c := by
  let P := toPhysical N ∘ radial F ε
  let w := P ∘ c.curve
  have lip := round_loop_lipschitz c
  have hs : ContDiff ℝ 1 (radial F ε) := (contDiff_const.mul hF).exp.smul contDiff_id
  obtain ⟨C,hC⟩ := hs.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0:E) 1) (isCompact_closedBall _ _)
  have maps : MapsTo c.curve (Icc 0 (2*π)) (closedBall (0:E) 1) := by
    intro t ht; simp [mem_closedBall,dist_zero_right,c.unit]
  have lv := hC.comp lip maps
  have lp : LipschitzWith K (toPhysical N) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [physical_dist,dist_eq_norm]; exact up _
  have lw := lp.comp_lipschitzOnWith lv
  have small : Icc (0:ℝ) π ⊆ Icc 0 (2*π) := Icc_subset_Icc le_rfl (by linarith [pi_pos])
  have wlip := lw.mono small
  have bvId : BoundedVariationOn (id : ℝ→ℝ) (Icc 0 π) := (monotone_id.monotoneOn (Icc 0 π)).boundedVariationOn (C:=π) (fun x hx ↦ by simpa [abs_of_nonneg hx.1] using hx.2)
  have wBV : BoundedVariationOn w (Icc 0 π) := wlip.comp_boundedVariationOn (fun _ hx ↦ hx) bvId
  refine ⟨w,wlip.continuousOn,wBV,?_,?_,?_⟩
  · intro t ht; change N (toRound N (toPhysical N (radial F ε (c.curve t))))=1
    rw [toRound_toPhysical];exact unit _ (c.unit t)
  · have H := c.anti 0
    rw [zero_add] at H
    change P (c.curve π)= -P (c.curve 0)
    rw [H]; simp [P,radial,even,smul_neg,toPhysical]; rfl
  have Pe : ∀x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y) := by
    intro x y
    have E (z : E) : P (-z)= -P z := by simp [P,radial,even,smul_neg,toPhysical]; rfl
    rw [E,E,edist_dist,edist_dist,dist_neg_neg]
  have ehalf : c.curve π = -c.curve 0 := by simpa using c.anti 0
  have sub : EqOn (alternating pi_pos c.curve) c.curve (Icc 0 (2*π)) := by
    intro t ht
    by_cases h : t≤π
    · exact alternating_first pi_pos c.curve ehalf ⟨ht.1,h⟩
    · have h' := alternating_second pi_pos c.curve ehalf ⟨(le_of_not_ge h),ht.2⟩
      rw [h']; have H := c.anti (t-π); rw [sub_add_cancel] at H; exact H.symm
  have V := alternating_variation pi_pos c.curve ehalf P Pe
  rw [eVariationOn.congr sub.comp_left] at V
  have B := physical_variation_le_integral N hom up (by positivity : 0≤2*π) lv
  have I : (0:ℝ) ≤ inducedLength F ε c := intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ by unfold Pullback.gauge; positivity)
  simp only [eqN] at B
  change eVariationOn w (Icc 0 (2*π)) ≤ ENNReal.ofReal (inducedLength F ε c) at B
  rw [V] at B
  have T := ENNReal.toReal_mono ENNReal.ofReal_ne_top B
  rw [ENNReal.toReal_ofReal I,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at T
  exact T

#print axioms actual_loop_upper
end
end KiwiLean.S0002.Arclength

```

## KiwiLean/S0002/ActualGirthInfimum.lean
```lean
import KiwiLean.S0002.ActualPathLower
import KiwiLean.S0002.ActualPathUpper
import KiwiLean.S0002.GirthContinuity

/-! The infimum taken in one round parameter sphere equals the actual
unrestricted norm-sphere girth, including arbitrary continuous rectifiable
paths that were not parameterized as a radial graph. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory NormedSpace
open _root_.KiwiLean.S0002.Pullback GaugeMetric GirthContinuity
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure PhysicalHalfPath (N : AddGroupNorm E) where
  curve : ℝ→Space N
  continuous : ContinuousOn curve (Icc 0 π)
  bv : BoundedVariationOn curve (Icc 0 π)
  unit : ∀ t∈Icc 0 π,N (toRound N (curve t))=1
  anti : curve π= -curve 0

def physicalLength {N : AddGroupNorm E} (w : PhysicalHalfPath N) : ℝ :=
    2*(eVariationOn w.curve (Icc 0 π)).toReal

theorem actual_girth_infimum (N : AddGroupNorm E) (F : E→ℝ) (ε : ℝ)
    (hF : ContDiff ℝ 1 F) (even : ∀ x,F (-x)=F x) (eqN : ∀ x,N x=Pullback.gauge F ε x)
    (hom : ∀ r : ℝ,∀ x : E,N (r • x)=|r| * N x) (nc : Continuous (N : E→ℝ))
    {κ K : ℝ≥0} (low : ∀ x : E,‖x‖≤κ*N x) (up : ∀ x : E,N x≤K*‖x‖)
    {r : ℝ} (hr : 0<r) (rad : ∀ x : E,N x=1 → r≤‖x‖)
    (inverse : ∀ x : E,N x=1 → radial F ε (normalize x)=x)
    (unit : ∀ x : E,‖x‖=1→N (radial F ε x)=1)
    [Nonempty (RoundSpeedLoop E)] :
    value (physicalLength (N:=N)) = value (inducedLength F ε) := by
  have upPath (c : RoundSpeedLoop E) : ∃ w : PhysicalHalfPath N, physicalLength w≤inducedLength F ε c := by
    obtain ⟨w,wc,wb,wu,wa,wbnd⟩ := actual_loop_upper N F ε hF even eqN hom up unit c
    exact ⟨⟨w,wc,wb,wu,wa⟩,wbnd⟩
  haveI : Nonempty (PhysicalHalfPath N) := by obtain ⟨c⟩ := (inferInstance : Nonempty (RoundSpeedLoop E)); obtain ⟨w,_⟩:=upPath c; exact ⟨w⟩
  have nonneg (c : RoundSpeedLoop E) : (0:ℝ) ≤ inducedLength F ε c :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ by unfold Pullback.gauge; positivity)
  have nphys (w : PhysicalHalfPath N) : 0≤physicalLength w := by unfold physicalLength; positivity
  apply le_antisymm
  · apply le_csInf (range_nonempty _)
    rintro z ⟨c,rfl⟩
    obtain ⟨w,hw⟩:=upPath c
    exact (val_le _ nphys w).trans hw
  · apply le_csInf (range_nonempty _)
    rintro z ⟨w,rfl⟩
    have hp : ∀ a : ℝ,0<a→∀ x : E,N (a • x)=a*N x := fun a ha x ↦ by rw [hom,abs_of_pos ha]
    exact actual_doubled_path_lower N F ε hF even eqN hp nc low hr rad inverse
      (fun c ↦ val_le _ nonneg c) pi_pos.le w.curve w.continuous w.bv w.unit w.anti

#print axioms actual_girth_infimum
end
end KiwiLean.S0002.Arclength

```

## KiwiLean/S0002/TrialVariableJet.lean
```lean
import KiwiLean.S0002.TrialSpeedJet
import KiwiLean.S0002.RadialJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A variable curve normal graph needs the mixed ε/profile derivative,
not the fixed-frame scalar jet alone. In the quartic equator case both
first variation and tangential derivative vanish at zero. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real
open _root_.KiwiLean.S0002.Pullback

def shiftedDen (d : ℝ→ℝ) (ε : ℝ) := denominator (d ε) ε

theorem shiftedDen_jet (d : ℝ→ℝ) (hd : ContDiff ℝ 2 d) (d0 : d 0=0) :
    shiftedDen d 0=1 ∧ deriv (shiftedDen d) 0=0 ∧ deriv (deriv (shiftedDen d)) 0=0 := by
  let j (t : ℝ) := t*d t
  have jD : ∀ t,HasDerivAt j (d t+t*deriv d t) t := fun t ↦ by
    convert (hasDerivAt_id t).mul ((hd.differentiable (by decide) t).hasDerivAt) using 1
    · rfl
    · simp [id]
  have DP : ∀ t,0<shiftedDen d t := by intro t; unfold shiftedDen denominator; positivity
  have dr (t : ℝ) : HasDerivAt (shiftedDen d) (j t*(d t+t*deriv d t)/shiftedDen d t) t := by
    have H := ((jD t).pow 2).const_add 1
    convert H.sqrt (by positivity : 1+j t^2≠0) using 1
    · rfl
    · have eq : shiftedDen d t = Real.sqrt (1+j t^2) := by rfl
      rw [eq]; field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0<1+j t^2)]
      simp only [Pi.pow_apply,Nat.cast_ofNat]; ring
  have R0 : shiftedDen d 0=1 := by simp [shiftedDen,denominator]
  have j0 : j 0=0 := by simp [j]
  refine ⟨R0,by rw [(dr 0).deriv,j0]; simp,?_⟩
  have DD := (hd.differentiable_deriv_two 0).hasDerivAt
  have B := ((hd.differentiable (by decide) 0).hasDerivAt).add ((hasDerivAt_id (0:ℝ)).mul DD)
  have H := (((jD 0).mul B).div (dr 0) (DP 0).ne').deriv
  rw [funext fun t ↦ (dr t).deriv]
  convert H using 1
  · rfl
  · simp [j0,R0,d0]

/-- The actual second derivative of the complete speed expression when
round curve, normal profile and tangent direction vary jointly. -/
theorem variable_speed_jet (a d : ℝ→ℝ) (ha : ContDiff ℝ 2 a) (hd : ContDiff ℝ 2 d)
    (a0 : a 0=0) (d0 : d 0=0) (h k : ℝ) :
    let L (t : ℝ) := Real.exp (t*a t)*shiftedDen d t*trialSpeed h k t
    L 0=1 ∧ deriv L 0=0 ∧ deriv (deriv L) 0=2*deriv a 0+k^2-h^2 := by
  let A (t : ℝ) := Real.exp (t*a t)
  let B (t : ℝ) := shiftedDen d t
  let C := trialSpeed h k
  have AJ (t : ℝ) : HasDerivAt A (A t*(a t+t*deriv a t)) t := by
    simpa [A,id] using ((hasDerivAt_id t).mul ((ha.differentiable (by decide) t).hasDerivAt)).exp
  have Ac : ContDiff ℝ 2 A := (contDiff_id.mul ha).exp
  have Bc : ContDiff ℝ 2 B := by
    unfold B shiftedDen denominator
    apply (show ContDiff ℝ 2 (fun t : ℝ => 1+(t*d t)^2) by fun_prop).sqrt
    intro t; positivity
  have Cc : ContDiff ℝ 2 C := by
    unfold C trialSpeed
    have H : ContDiff ℝ 2 (fun t : ℝ => 1+(t*h)^2+(t*k)^2) := by fun_prop
    exact (H.sqrt (fun _ => by positivity)).div (by fun_prop) (fun _ => by positivity)
  have AD (t : ℝ) := (Ac.differentiable (by decide) t).hasDerivAt
  have BD (t : ℝ) := (Bc.differentiable (by decide) t).hasDerivAt
  have CD (t : ℝ) := (Cc.differentiable (by decide) t).hasDerivAt
  have AD' := (Ac.differentiable_deriv_two 0).hasDerivAt
  have BD' := (Bc.differentiable_deriv_two 0).hasDerivAt
  have CD' := (Cc.differentiable_deriv_two 0).hasDerivAt
  have A0 : A 0=1 := by simp [A]
  have A1 : deriv A 0=0 := by rw [(AJ 0).deriv,A0,a0];simp
  have A2 : deriv (deriv A) 0=2*deriv a 0 := by
    have hh := ((ha.differentiable (by decide) 0).hasDerivAt).add ((hasDerivAt_id (0:ℝ)).mul (ha.differentiable_deriv_two 0).hasDerivAt)
    have ee := ((AJ 0).mul hh).deriv
    rw [funext fun t ↦ (AJ t).deriv]
    convert ee using 1
    · rfl
    · simp [A0,a0];ring
  obtain ⟨B0,B1,B2⟩ : B 0=1 ∧ deriv B 0=0 ∧ deriv (deriv B) 0=0 := shiftedDen_jet d hd d0
  obtain ⟨C1,C2⟩ : deriv C 0=0 ∧ deriv (deriv C) 0=k^2-h^2 := trialSpeed_jet h k
  have C0 : C 0=1 := trialSpeed_zero h k
  change A 0*B 0*C 0=1 ∧ deriv (fun t ↦ A t*B t*C t) 0=0 ∧ _
  have D (t : ℝ) : deriv (fun x ↦ A x*B x*C x) t=(deriv A t*B t+A t*deriv B t)*C t+(A t*B t)*deriv C t :=
    (((AD t).mul (BD t)).mul (CD t)).deriv
  refine ⟨by rw [A0,B0,C0];ring,by rw [D,A0,A1,B0,B1,C0,C1];ring,?_⟩
  have e := ((((AD'.mul (BD 0)).add ((AD 0).mul BD')).mul (CD 0)).add (((AD 0).mul (BD 0)).mul CD')).deriv
  rw [funext D]
  convert e using 1
  simp only [Pi.mul_apply,Pi.add_apply,A0,A1,A2,B0,B1,B2,C0,C1,C2];ring

end
end KiwiLean.S0002.PhysicalFourier

```

## KiwiLean/S0002/NegativeTrialFrame.lean
```lean
import KiwiLean.S0002.NegativeRDirection
import KiwiLean.S0002.EuclideanOrbit
import KiwiLean.S0002.TrialGeometry
import Mathlib.Data.Fin.VecNotation

/-! Concrete orthonormal equator for the quartic negative direction. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real StereographicFrame Perturbation NegativeRDirection
open scoped InnerProductSpace

def e : E := xyz.symm ![ea,-ea,0]
def g : E := xyz.symm ![eb,eb,-2*eb]
def n : E := xyz.symm normal

def q (x : E) : ℝ := quartic (xyz x)

theorem q_smooth (k : WithTop ℕ∞) : ContDiff ℝ k q := by unfold q quartic rIn; fun_prop

theorem q_deriv (x v : E) : fderiv ℝ q x v=fderiv ℝ quartic (xyz x) (xyz v) := by
  have H : Differentiable ℝ quartic := by unfold quartic rIn; fun_prop
  exact congrArg (fun L : E→L[ℝ] ℝ ↦ L v) (((H _).hasFDerivAt.comp x xyz.hasFDerivAt).fderiv)

private theorem inner_xyz (x y : E) : ⟪x,y⟫_ℝ=StereographicFrame.dot (xyz x) (xyz y) := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,StereographicFrame.dot,xyz,Real.inner_apply]; ring
private theorem squares' : ea^2=1/2 ∧ eb^2=1/6 ∧ en^2=1/3 := by norm_num [ea,eb,en,div_pow,Real.sq_sqrt]

theorem xyz_e : xyz e= ![ea,-ea,0] := xyz.apply_symm_apply _
theorem xyz_g : xyz g= ![eb,eb,-2*eb] := xyz.apply_symm_apply _
theorem xyz_n : xyz n=normal := xyz.apply_symm_apply _

theorem eu : ‖e‖=1 := by
  have H := inner_xyz e e
  rw [real_inner_self_eq_norm_sq,xyz_e] at H
  simp [StereographicFrame.dot] at H
  nlinarith only [H,squares'.1,norm_nonneg e]
theorem gu : ‖g‖=1 := by
  have H := inner_xyz g g
  rw [real_inner_self_eq_norm_sq,xyz_g] at H
  simp [StereographicFrame.dot] at H
  nlinarith only [H,squares'.2.1,norm_nonneg g]
theorem nu : ‖n‖=1 := by
  have H := inner_xyz n n
  rw [real_inner_self_eq_norm_sq,xyz_n] at H
  simp [StereographicFrame.dot,normal] at H
  nlinarith only [H,squares'.2.2,norm_nonneg n]
theorem eg : ⟪e,g⟫_ℝ=0 := by rw [inner_xyz,xyz_e,xyz_g]; simp [StereographicFrame.dot]; ring
theorem en0 : ⟪e,n⟫_ℝ=0 := by rw [inner_xyz,xyz_e,xyz_n]; simp [StereographicFrame.dot,normal]; ring
theorem gn : ⟪g,n⟫_ℝ=0 := by rw [inner_xyz,xyz_g,xyz_n]; simp [StereographicFrame.dot,normal]; ring

def b (t : ℝ) := orbitPoint e g t
def v (t : ℝ) := orbitVelocity e g t

theorem b_xyz (t : ℝ) : xyz (b t)=base t := by
  unfold b orbitPoint
  rw [map_add,map_smul,map_smul,xyz_e,xyz_g]
  funext i; fin_cases i <;> simp [base] <;> ring

theorem b_unit (t : ℝ) : ‖b t‖=1 := (orbit_unit e g eu gu eg t).1
theorem v_unit (t : ℝ) : ‖v t‖=1 := (orbit_unit e g eu gu eg t).2
theorem b_v (t : ℝ) : ⟪b t,v t⟫_ℝ=0 := by
  have ge : ⟪g,e⟫_ℝ=0 := (real_inner_comm ..).trans eg
  simp [b,v,orbitPoint,orbitVelocity,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,eu,gu,eg,ge];ring
theorem b_n (t : ℝ) : ⟪b t,n⟫_ℝ=0 := by simp [b,orbitPoint,inner_add_left,real_inner_smul_left,en0,gn]
theorem v_n (t : ℝ) : ⟪v t,n⟫_ℝ=0 := by simp [v,orbitVelocity,inner_add_left,real_inner_smul_left,en0,gn]

theorem on_b (t : ℝ) : q (b t)=1/4 := by rw [q,b_xyz]; exact actual_quartic t
theorem on_v (t : ℝ) : q (v t)=1/4 := by rw [←show b (t+π/2)=v t by simp [b,v]];exact on_b _
theorem dn_b (t : ℝ) : fderiv ℝ q (b t) n=Real.sqrt 2*Real.sin (3*t) := by
  rw [q_deriv,b_xyz,xyz_n];exact actual_normal_third_mode t
theorem dn_v (t : ℝ) : fderiv ℝ q (v t) n=Real.sqrt 2*Real.sin (3*(t+π/2)) := by
  rw [←show b (t+π/2)=v t by simp [b,v]];exact dn_b _
theorem tangent_derivative_zero (t : ℝ) : fderiv ℝ q (b t) (v t)=0 := by
  have D := (((q_smooth 1).differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t (deriv_point e g t)
  change HasDerivAt (q ∘ b) _ t at D
  have C : q ∘ b=fun _ => (1/4:ℝ) := funext on_b
  rw [C] at D
  exact D.unique (hasDerivAt_const _ _)

#print axioms dn_b
#print axioms tangent_derivative_zero
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial

```

## KiwiLean/S0002/TrialParameterGeometry.lean
```lean
import KiwiLean.S0002.TrialSpeedJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! True derivative of the moving position and unit velocity with respect
to the perturbation parameter, at zero. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real NormedSpace
open scoped InnerProductSpace

theorem trialDen_deriv_zero (h : ℝ) : HasDerivAt (trialDen h) 0 0 := by
  have T := (((hasDerivAt_id (0:ℝ)).mul_const h).pow 2).const_add 1
  convert T.sqrt (by norm_num : (1:ℝ)+(0*h)^2≠0) using 1
  · rfl
  · norm_num

theorem trialDen_zero (h : ℝ) : trialDen h 0=1 := by simp [trialDen]

theorem trialPoint_zero (b n : E) (h : ℝ) : trialPoint b n h 0=b := by simp [trialPoint,trialDen_zero]

theorem trialPoint_parameter (b n : E) (h : ℝ) :
  HasDerivAt (trialPoint b n h) (h • n) 0 := by
  have D := (trialDen_deriv_zero h).inv (trialDen_pos h 0).ne'
  have P := (hasDerivAt_const (0:ℝ) b).add (((hasDerivAt_id (0:ℝ)).mul_const h).smul_const n)
  convert (D.smul P) using 1
  · rfl
  · simp [trialDen_zero]

theorem trialVel_zero (b v n : E) (h k : ℝ) : trialVel b v n h k 0=v := by simp [trialVel,trialDen_zero]

theorem trialVel_parameter (b v n : E) (h k : ℝ) :
  HasDerivAt (trialVel b v n h k) (k • n) 0 := by
  have dd := trialDen_deriv_zero h
  have D := dd.inv (trialDen_pos h 0).ne'
  have D3 := dd.pow 3
  have A := D.smul_const v
  have B := (((hasDerivAt_id (0:ℝ)).mul_const k).div D3 (pow_ne_zero _ (trialDen_pos h 0).ne')).smul_const n
  have C := ((((hasDerivAt_id (0:ℝ)).pow 2).mul_const h).mul_const k).div D3 (pow_ne_zero _ (trialDen_pos h 0).ne')
  convert ((A.add B).sub (C.smul_const b)) using 1
  · rfl
  · simp [trialDen_zero]

def trialDirection (b v n : E) (h k ε : ℝ) := (trialSpeed h k ε)⁻¹ • trialVel b v n h k ε

theorem trialDirection_zero (b v n : E) (h k : ℝ) : trialDirection b v n h k 0=v := by simp [trialDirection,trialSpeed_zero,trialVel_zero]

theorem trialSpeed_smooth (h k : ℝ) : ContDiff ℝ 2 (trialSpeed h k) := by
  unfold trialSpeed
  exact ((show ContDiff ℝ 2 (fun t : ℝ => 1+(t*h)^2+(t*k)^2) by fun_prop).sqrt (fun _ => by positivity)).div (by fun_prop) (fun _ => by positivity)

theorem trialDirection_parameter (b v n : E) (h k : ℝ) :
  HasDerivAt (trialDirection b v n h k) (k • n) 0 := by
  have S := (trialSpeed_smooth h k).differentiable (by decide) 0
  have D := S.hasDerivAt
  rw [(trialSpeed_jet h k).1] at D
  have T := (D.inv (trialSpeed_pos h k 0).ne').smul (trialVel_parameter b v n h k)
  convert T using 1
  · rfl
  · simp [trialSpeed_zero]

theorem trialDirection_actual (b v n : E) (hb : ‖b‖=1) (hv : ‖v‖=1) (hn : ‖n‖=1)
    (hbv : ⟪b,v⟫_ℝ=0) (hbn : ⟪b,n⟫_ℝ=0) (hvn : ⟪v,n⟫_ℝ=0) (h k ε : ℝ) :
    trialDirection b v n h k ε=normalize (trialVel b v n h k ε) := by
  unfold trialDirection NormedSpace.normalize
  rw [trialSpeed_actual b v n hb hv hn hbv hbn hvn h k ε]

theorem parameter_smooth (b v n : E) (h k : ℝ) :
    ContDiff ℝ 2 (trialPoint b n h) ∧ ContDiff ℝ 2 (trialDirection b v n h k) := by
  have d : ContDiff ℝ 2 (trialDen h) := (show ContDiff ℝ 2 (fun t : ℝ => 1+(t*h)^2) by fun_prop).sqrt (fun _ => by positivity)
  have d3 := d.pow 3
  have dInv := d.inv (fun t => (trialDen_pos h t).ne')
  have T := trialSpeed_smooth h k
  have W := T.inv (fun t => (trialSpeed_pos h k t).ne')
  constructor
  · unfold trialPoint; exact dInv.smul (by fun_prop)
  · unfold trialDirection trialVel; apply W.smul
    exact ((dInv.smul contDiff_const).add (((show ContDiff ℝ 2 (fun t : ℝ => t*k) by fun_prop).div d3 (fun t => pow_ne_zero _ (trialDen_pos h t).ne')).smul contDiff_const)).sub
      (((show ContDiff ℝ 2 (fun t : ℝ => t^2*h*k) by fun_prop).div d3 (fun t => pow_ne_zero _ (trialDen_pos h t).ne')).smul contDiff_const)

end
end KiwiLean.S0002.PhysicalFourier

```

## KiwiLean/S0002/NegativeTrialJet.lean
```lean
import KiwiLean.S0002.NegativeTrialFrame
import KiwiLean.S0002.TrialParameterGeometry
import KiwiLean.S0002.TrialVariableJet

/-! Second-order integrand of the actual quartic trial curve. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real NormedSpace
open _root_.KiwiLean.S0002.Pullback
open scoped InnerProductSpace

def η (t : ℝ) := -Real.sqrt 2/2*Real.sin (3*t)
def η' (t : ℝ) := -Real.sqrt 2/2*3*Real.cos (3*t)
def U (t ε : ℝ) := trialPoint (b t) n (η t) ε
def V (t ε : ℝ) := trialVel (b t) (v t) n (η t) (η' t) ε
def Z (t ε : ℝ) := trialDirection (b t) (v t) n (η t) (η' t) ε
def D (t ε : ℝ) := fderiv ℝ q (U t ε) (Z t ε)
def Y (t ε : ℝ) := shiftedDirection (U t ε) (Z t ε) (D t ε) ε
def A (t ε : ℝ) := q (U t ε)-q (Y t ε)
def density (t ε : ℝ) := Real.exp (ε*A t ε)*shiftedDen (D t) ε*trialSpeed (η t) (η' t) ε

theorem η_derivative (t : ℝ) : HasDerivAt η (η' t) t := by
  convert (((hasDerivAt_id t).const_mul 3).sin.const_mul (-Real.sqrt 2/2)) using 1
  · rfl
  · simp [η'];ring

theorem u_derivative (t ε : ℝ) : HasDerivAt (fun x ↦ U x ε) (V t ε) t :=
  trial_velocity b η n ε t (v t) (η' t) (deriv_point e g t) (η_derivative t)

theorem U_unit (t ε : ℝ) : ‖U t ε‖=1 := trial_unit _ _ (b_unit t) nu (b_n t) _ _
theorem V_norm (t ε : ℝ) : ‖V t ε‖=trialSpeed (η t) (η' t) ε :=
  trialSpeed_actual _ _ _ (b_unit t) (v_unit t) nu (b_v t) (b_n t) (v_n t) _ _ _
theorem V_ne (t ε : ℝ) : V t ε≠0 := norm_ne_zero_iff.mpr (by rw [V_norm]; exact (trialSpeed_pos _ _ _).ne')

theorem U0 (t : ℝ) : U t 0=b t := trialPoint_zero ..
theorem Z0 (t : ℝ) : Z t 0=v t := trialDirection_zero ..
theorem D0 (t : ℝ) : D t 0=0 := by unfold D; rw [U0,Z0,tangent_derivative_zero]
theorem Y0 (t : ℝ) : Y t 0=v t := by unfold Y shiftedDirection denominator; simp [Z0]
theorem A0 (t : ℝ) : A t 0=0 := by unfold A;rw [U0,Y0,on_b,on_v,sub_self]

theorem Ujet (t : ℝ) : HasDerivAt (U t) (η t • n) 0 := trialPoint_parameter ..
theorem Zjet (t : ℝ) : HasDerivAt (Z t) (η' t • n) 0 := trialDirection_parameter ..

theorem smooth_t (t : ℝ) : ContDiff ℝ 2 (U t) ∧ ContDiff ℝ 2 (Z t) ∧ ContDiff ℝ 2 (D t) := by
  obtain ⟨Us,Zs⟩ := parameter_smooth (b t) (v t) n (η t) (η' t)
  exact ⟨Us,Zs,(((q_smooth 3).fderiv_right (m:=2) (by decide)).comp Us).clm_apply Zs⟩

theorem Yjet (t : ℝ) : HasDerivAt (Y t) (η' t • n) 0 := by
  have ds := (smooth_t t).2.2
  have ds' := (ds.differentiable (by decide) 0).hasDerivAt
  have J := (hasDerivAt_id (0:ℝ)).mul ds'
  have J0 : HasDerivAt (fun ε : ℝ ↦ ε*D t ε) 0 0 := by simpa [D0] using J
  have R := (((J0.pow 2).const_add 1).sqrt (by norm_num : (1:ℝ)+(0*D t 0)^2≠0))
  have R0 : HasDerivAt (shiftedDen (D t)) 0 0 := by convert R using 1 <;> simp [shiftedDen,denominator]
  have W := ((R0.inv (by simp [shiftedDen,denominator])).smul ((Zjet t).add (J0.smul (Ujet t))))
  convert W using 1
  · rfl
  · simp [shiftedDen,denominator,D0]

theorem A_derivative (t : ℝ) : deriv (A t) 0=(η t)*(Real.sqrt 2*Real.sin (3*t))-(η' t)*(Real.sqrt 2*Real.sin (3*(t+π/2))) := by
  have d := (q_smooth 1).differentiable (by decide)
  have X := ((d _).hasFDerivAt.comp_hasDerivAt 0 (Ujet t)).sub ((d _).hasFDerivAt.comp_hasDerivAt 0 (Yjet t))
  rw [show A t=(fun ε ↦ q (U t ε)-q (Y t ε)) by rfl,X.deriv,U0,Y0,map_smul,map_smul,dn_b,dn_v];rfl

theorem A_smooth (t : ℝ) : ContDiff ℝ 2 (A t) := by
  obtain ⟨U2,Z2,D2⟩ := smooth_t t
  have J : ContDiff ℝ 2 (fun ε : ℝ ↦ ε*D t ε) := contDiff_id.mul D2
  have den : ContDiff ℝ 2 (shiftedDen (D t)) := (show ContDiff ℝ 2 (fun ε : ℝ => 1+(ε*D t ε)^2) by fun_prop).sqrt (fun _ => by positivity)
  have Y2 : ContDiff ℝ 2 (Y t) := (den.inv (fun x => by unfold shiftedDen denominator; positivity)).smul (Z2.add (J.smul U2))
  exact ((q_smooth 2).comp U2).sub ((q_smooth 2).comp Y2)

theorem density_jet (t : ℝ) : density t 0=1 ∧ deriv (density t) 0=0 ∧
  deriv (deriv (density t)) 0=2*((η t)*(Real.sqrt 2*Real.sin (3*t))-(η' t)*(Real.sqrt 2*Real.sin (3*(t+π/2))))+(η' t)^2-(η t)^2 := by
  have H := variable_speed_jet (A t) (D t) (A_smooth t) (smooth_t t).2.2 (A0 t) (D0 t) (η t) (η' t)
  simpa only [density,A_derivative] using H

theorem density_actual (t ε : ℝ) : gauge q ε (deriv (fun x ↦ radial q ε (U x ε)) t)=density t ε := by
  have H := physical_speed q ε (fun x ↦ U x ε) t (V t ε) (u_derivative t ε) (fun x ↦ U_unit x ε) (V_ne t ε) ((q_smooth 1).differentiable (by decide) _)
  dsimp only at H
  have P : normalize (V t ε)=Z t ε := (trialDirection_actual _ _ _ (b_unit t) (v_unit t) nu (b_v t) (b_n t) (v_n t) (η t) (η' t) ε).symm
  rw [V_norm,P] at H
  rw [H]
  unfold density A Y D unitSpeedFactor shiftedDen
  ring

#print axioms density_jet
#print axioms density_actual
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial

```
