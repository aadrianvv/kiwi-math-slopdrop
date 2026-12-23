import KiwiLean.R404.Dec23ArmWindowPropagation
/-! An all-scale lower estimate from one fraction of the window, with
no monotonicity assumption in the Bernoulli parameter. This is the
direction not provided by the earlier upper-only SpatialArmWindow. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
open RectPivotal

theorem two_sided_arms_widen {a δ b q k U:ℝ} (ap:0<a) (δp:0<δ) (bp:0<b)
    (qp:0<q) (q1:q≤1) (kp:0<k) (Up:0<U):
    ∃ k' U':ℝ,0<k' ∧ 0<U' ∧ ∀ᶠ R:ℝ in atTop, ∀p:Set.Icc (0:ℝ) 1,
      StripWindow p q ⌊a*R⌋₊ →
      (∀ L:ℕ,0<L→(L:ℝ)≤δ*R→k*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
        (siteLaw p).real (fullPlaneArm 0 L)≤U*(L:ℝ)^(-armExponent)) →
      ∀L:ℕ,0<L→(L:ℝ)≤b*R→k'*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
        (siteLaw p).real (fullPlaneArm 0 L)≤U'*(L:ℝ)^(-armExponent) := by
  let u:=min (δ/4) (b/4)
  have up:0<u:=lt_min (by positivity) (by positivity)
  have uδ:u≤δ/4:=min_le_left _ _
  have ub:u≤b/4:=min_le_right _ _
  let Y:=max 1 (2*b/u)
  have Y1:1≤Y:=le_max_left _ _
  have Yp:0<Y:=zero_lt_one.trans_le Y1
  let J:=max 100 (max ⌈16*b/u⌉₊ ⌈4*b/a⌉₊)
  have J1:100≤J:=le_max_left _ _
  have Ju:16*b≤(J:ℝ)*u:=(div_le_iff₀ up).mp ((Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_left ⌈16*b/u⌉₊ ⌈4*b/a⌉₊).trans (le_max_right 100 _))))
  have Ja:4*b≤(J:ℝ)*a:=(div_le_iff₀ ap).mp ((Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_right ⌈16*b/u⌉₊ ⌈4*b/a⌉₊).trans (le_max_right 100 _))))
  let v:=q^(2*J+1)
  have vp:0<v:=pow_pos qp _
  have v1:v≤1:=pow_le_one₀ qp.le q1
  have v5:0<v^5:=pow_pos vp _
  have v5le:v^5≤1:=pow_le_one₀ vp.le v1
  have ae:0≤armExponent:=by norm_num [armExponent]
  have Yu:1≤Y^armExponent:=Real.one_le_rpow Y1 ae
  refine ⟨k*v^5,U*Y^armExponent,mul_pos kp v5,mul_pos Up (Real.rpow_pos_of_pos Yp _),?_⟩
  have blow (w:ℝ) (wp:0<w) (n:ℝ):∀ᶠ R:ℝ in atTop,n≤w*R:=
    ((tendsto_const_mul_atTop_of_pos wp).mpr tendsto_id).eventually (eventually_ge_atTop _)
  filter_upwards [blow u up 160,blow a ap 2,eventually_gt_atTop (0:ℝ)] with R uR aR Rp p strip smallArm L Lp size
  let t:=⌊u*R⌋₊
  let m:=⌊a*R⌋₊
  have tHi:(t:ℝ)≤u*R:=Nat.floor_le (mul_pos up Rp).le
  have tLow:u*R<(t:ℝ)+1:=Nat.lt_floor_add_one _
  have mLow:a*R<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have ht:20≤t:=Nat.le_floor (by norm_num;linarith only [uR])
  have mh:1≤m:=Nat.le_floor (by norm_num;linarith only [aR])
  have small:((t+1:ℕ):ℝ)≤δ*R:=by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right uδ Rp.le,tHi,uR]
  have hL:0<(L:ℝ):=by exact_mod_cast Lp
  by_cases near:(L:ℝ)≤δ*R
  · obtain ⟨lo,hi⟩:=smallArm L Lp near
    refine ⟨(mul_le_mul_of_nonneg_right (mul_le_of_le_one_right kp.le v5le) (by positivity)).trans lo,
      hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right Up.le Yu) (by positivity))⟩
  · have tl : t+1≤L:=by exact_mod_cast (small.trans (le_of_not_ge near))
    have fin := smallArm (t+1) (Nat.succ_pos _) small
    have rr : 0<((t+1:ℕ):ℝ):=by positivity
    have wJ: (16*b)*R≤(J:ℝ)*(u*R):=by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right Ju Rp.le
    have wA: (4*b)*R≤(J:ℝ)*(a*R):=by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right Ja Rp.le
    have t8:t≤8*(t/4):=by omega
    have t16:u*R≤16*((t/4:ℕ):ℝ):=by
      have z: (t:ℝ)≤8*((t/4:ℕ):ℝ):=by exact_mod_cast t8
      linarith only [z,tLow,uR]
    have m2:a*R≤2*(m:ℝ):=by linarith
    have hshape:L≤J*(t/4):=by
      have z := mul_le_mul_of_nonneg_left t16 (Nat.cast_nonneg J)
      exact_mod_cast (show (L:ℝ)≤(J:ℝ)*((t/4:ℕ):ℝ) by nlinarith only [size,wJ,z])
    have hwidth:L≤J*m:=by
      have z := mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg J)
      exact_mod_cast (show (L:ℝ)≤(J:ℝ)*(m:ℝ) by nlinarith only [size,wA,z,hL])
    have hcirc:2*t≤J*m:=by
      have z:=mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg J)
      have v:=mul_le_mul_of_nonneg_right ub Rp.le
      exact_mod_cast (show 2*(t:ℝ)≤(J:ℝ)*(m:ℝ) by nlinarith only [tHi,v,wA,z,mul_pos bp Rp])
    have grow:=KiwiLean.R404.Triangular.StripWindow.propagate_origin_arm strip mh ht (by omega : 20≤J) (by omega) hshape hwidth hcirc
    have rpow:=Real.rpow_le_rpow_of_nonpos rr (show ((t+1:ℕ):ℝ)≤L by exact_mod_cast tl) (neg_nonpos.mpr ae)
    have shell : (siteLaw p).real (fullPlaneArm 0 L)≤(siteLaw p).real (fullPlaneArm 0 (t+1)) :=
      measureReal_mono (fun _ ⟨x,hx,w⟩=>⟨x,tl.trans hx,w⟩)
    have Ybound:(L:ℝ)≤Y*((t+1:ℕ):ℝ):=by
      have v:2*b≤Y*u:=(div_le_iff₀ up).mp (le_max_right _ _)
      have A:=mul_le_mul_of_nonneg_right v Rp.le
      have B:=mul_le_mul_of_nonneg_left tLow.le Yp.le
      push_cast
      nlinarith only [size,A,B,mul_pos bp Rp]
    have hi:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL Ybound (neg_nonpos.mpr ae)) (Real.rpow_nonneg Yp.le armExponent)
    rw [Real.mul_rpow Yp.le rr.le,←mul_assoc,←Real.rpow_add Yp,add_neg_cancel,Real.rpow_zero,one_mul] at hi
    constructor
    · calc k*v^5*(L:ℝ)^(-armExponent) = (k*(L:ℝ)^(-armExponent))*v^5 := by ring
           _ ≤ _ := ((mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left rpow kp.le).trans fin.1) v5.le).trans grow)
    · exact shell.trans (fin.2.trans ((mul_le_mul_of_nonneg_left hi Up.le).trans_eq (by ring)))

#print axioms two_sided_arms_widen
end KiwiLean.R404.Triangular
