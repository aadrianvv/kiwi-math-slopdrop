module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact rational stationarity fields and their two moments

FIXED-COUNTS.md §2, lines 42–60. On an active unit mark, conjugation
is inversion. This identifies the reflected half of the boundary
field with a real part at the inner scaled argument x/R². Testing
all complex coefficients then gives the full complex equations,
including Q' from the double-pole field.
-/

namespace KiwiLean.R400.FixedStationarityFields

open Complex
open scoped BigOperators ComplexConjugate
noncomputable section

def diskField (R : ℝ) (coeff z : ℂ) : ℂ :=
  coeff - conj coeff*z^2/(R:ℂ)^2

def poleField (R : ℝ) (coeff x z : ℂ) : ℂ :=
  coeff/(z-x) - conj coeff*z^3/((R:ℂ)^2*((R:ℂ)^2-conj x*z))

def doublePoleField (R : ℝ) (coeff x z : ℂ) : ℂ :=
  coeff/(z-x)^2 - conj coeff*z^4/((R:ℂ)^2*((R:ℂ)^2-conj x*z)^2)

def poleKernel (R : ℝ) (z x : ℂ) : ℂ :=
  1/(z*(z-x)) - ((R:ℂ)^4)⁻¹/(z*(z-x/(R:ℂ)^2))

def poleKernelPrime (R : ℝ) (z x : ℂ) : ℂ :=
  1/(z*(z-x)^2) - ((R:ℂ)^6)⁻¹/(z*(z-x/(R:ℂ)^2)^2)

private theorem unit_ne {z : ℂ} (unit : ‖z‖=1) : z ≠ 0 :=
  norm_pos_iff.mp (by rw [unit]; norm_num)

private theorem field_denominators {R : ℝ} {z x : ℂ}
    (large : 1<R) (unit : ‖z‖=1) (xInside : ‖x‖<R) :
    (R:ℂ) ≠ 0 ∧ (R:ℂ)^2-conj x*z ≠ 0 ∧ z-x/(R:ℂ)^2 ≠ 0 := by
  have rpos : 0<R := zero_lt_one.trans large
  have rn : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rpos.ne'
  have order : R < R^2 := by nlinarith [mul_pos rpos (sub_pos.mpr large)]
  have radialNorm : ‖(R:ℂ)^2‖=R^2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rpos]
  refine ⟨rn, ?_, ?_⟩
  · intro e
    have n := congrArg norm (sub_eq_zero.mp e)
    rw [radialNorm,norm_mul,Complex.norm_conj,unit,mul_one] at n
    exact (xInside.trans order).ne' n
  · intro e
    have n := congrArg norm (sub_eq_zero.mp e)
    rw [unit,norm_div,radialNorm] at n
    have small : ‖x‖/R^2 < 1 := (div_lt_one (by positivity)).2 (xInside.trans order)
    linarith

private theorem disk_re {R : ℝ} {coeff z : ℂ} (large : 1<R) (unit : ‖z‖=1) :
    (diskField R coeff z/z).re=(1-1/R^2)*(conj coeff*z).re := by
  have zn := unit_ne unit
  have rp : 0<R := zero_lt_one.trans large
  have rn : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rp.ne'
  have e : diskField R coeff z/z = conj (conj coeff*z) -
      ((1/R^2:ℝ):ℂ)*(conj coeff*z) := by
    rw [diskField, map_mul, Complex.conj_conj, ← Complex.inv_eq_conj unit]
    push_cast
    field_simp [zn, rn]
  rw [e, Complex.sub_re, Complex.conj_re, Complex.re_ofReal_mul]
  ring

private theorem simple_reflection {R : ℝ} {coeff x z : ℂ}
    (large : 1<R) (unit : ‖z‖=1) (xInside : ‖x‖<R) :
    (conj coeff*z^3/((R:ℂ)^2*((R:ℂ)^2-conj x*z)))/z =
      conj (coeff*((R:ℂ)^4)⁻¹/(z*(z-x/(R:ℂ)^2))) := by
  obtain ⟨rn,dn,sn⟩ := field_denominators large unit xInside
  have zn := unit_ne unit
  have qr : z⁻¹ - conj x/(R:ℂ)^2 ≠ 0 := by
    have hn : conj (z-x/(R:ℂ)^2) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 sn
    simpa only [map_sub, map_div₀, map_pow, Complex.conj_ofReal, ← Complex.inv_eq_conj unit] using hn
  simp only [map_div₀, map_mul, map_inv₀, map_sub, map_pow,
    Complex.conj_ofReal, ← Complex.inv_eq_conj unit]
  have rel : ((R:ℂ)^2-conj x*z) = (R:ℂ)^2*z*(z⁻¹-conj x/(R:ℂ)^2) := by
    field_simp [rn,zn]
  rw [rel]
  field_simp [rn,zn,qr]

private theorem double_reflection {R : ℝ} {coeff x z : ℂ}
    (large : 1<R) (unit : ‖z‖=1) (xInside : ‖x‖<R) :
    (conj coeff*z^4/((R:ℂ)^2*((R:ℂ)^2-conj x*z)^2))/z =
      conj (coeff*((R:ℂ)^6)⁻¹/(z*(z-x/(R:ℂ)^2)^2)) := by
  obtain ⟨rn,dn,sn⟩ := field_denominators large unit xInside
  have zn := unit_ne unit
  have qr : z⁻¹ - conj x/(R:ℂ)^2 ≠ 0 := by
    have hn : conj (z-x/(R:ℂ)^2) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 sn
    simpa only [map_sub, map_div₀, map_pow, Complex.conj_ofReal, ← Complex.inv_eq_conj unit] using hn
  simp only [map_div₀, map_mul, map_inv₀, map_sub, map_pow,
    Complex.conj_ofReal, ← Complex.inv_eq_conj unit]
  have rel : ((R:ℂ)^2-conj x*z) = (R:ℂ)^2*z*(z⁻¹-conj x/(R:ℂ)^2) := by
    field_simp [rn,zn]
  rw [rel]
  field_simp [rn,zn,qr]

theorem pole_radial_eq {R : ℝ} {coeff x z : ℂ} (large : 1<R) (unit : ‖z‖=1)
    (xInside : ‖x‖<R) :
    (poleField R coeff x z/z).re=(coeff*poleKernel R z x).re := by
  rw [poleField, sub_div, Complex.sub_re, simple_reflection large unit xInside, Complex.conj_re,
    poleKernel, mul_sub coeff, Complex.sub_re]
  simp only [div_div, ← mul_div_assoc, mul_one]
  rw [mul_comm (z-x) z]

theorem double_pole_radial_eq {R : ℝ} {coeff x z : ℂ} (large : 1<R) (unit : ‖z‖=1)
    (xInside : ‖x‖<R) :
    (doublePoleField R coeff x z/z).re=(coeff*poleKernelPrime R z x).re := by
  rw [doublePoleField, sub_div, Complex.sub_re, double_reflection large unit xInside, Complex.conj_re,
    poleKernelPrime, mul_sub coeff, Complex.sub_re]
  simp only [div_div, ← mul_div_assoc, mul_one]
  rw [mul_comm ((z-x)^2) z]

private theorem weightedRe {ι : Type*} [Fintype ι] (w : ι → ℝ) (a : ι → ℂ) :
    (∑ i, (w i:ℂ)*a i).re = ∑ i, w i*(a i).re := by
  change Complex.reCLM _ = _
  rw [map_sum]
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private theorem re_self_zero {A : ℂ} (eq : (conj A*A).re=0) : A=0 := by
  rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_re] at eq
  exact norm_eq_zero.mp (by nlinarith)

theorem disk_moment_of_stationarity {ι : Type*} [Fintype ι]
    (marks : ι → ℂ) (w : ι → ℝ) (unit : ∀ i, ‖marks i‖=1)
    {R : ℝ} (large : 1<R)
    (stationary : ∀ coeff : ℂ, ∑ i, w i*(diskField R coeff (marks i)/marks i).re=0) :
    ∑ i, (w i:ℂ)*marks i = 0 := by
  let A := ∑ i, (w i:ℂ)*marks i
  have eq := stationary A
  simp_rw [disk_re large (unit _)] at eq
  have h : (∑ i, w i*((1-1/R^2)*(conj A*marks i).re)) =
      (1-1/R^2)*(conj A*A).re := by
    calc
      _ = (1-1/R^2)*(∑ i, w i*(conj A*marks i).re) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [← weightedRe]
        congr 2
        change _ = conj A*(∑ i, (w i:ℂ)*marks i)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have rp : 0<R := zero_lt_one.trans large
  have pos : 0 < 1-1/R^2 := by
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).2
    nlinarith
  rw [h] at eq
  exact re_self_zero ((mul_eq_zero.mp eq).resolve_left pos.ne')

def H {ι : Type*} [Fintype ι] (marks : ι → ℂ) (w : ι → ℝ) (x : ℂ) : ℂ :=
  ∑ i, (w i:ℂ)/(marks i*(marks i-x))

def Q {ι : Type*} [Fintype ι] (marks : ι → ℂ) (w : ι → ℝ) (R : ℝ) (x : ℂ) : ℂ :=
  H marks w x - ((R:ℂ)^4)⁻¹*H marks w (x/(R:ℂ)^2)

theorem Q_eq_kernel_sum {ι : Type*} [Fintype ι]
    (marks : ι → ℂ) (w : ι → ℝ) (R : ℝ) (x : ℂ) :
    Q marks w R x = ∑ i, (w i:ℂ)*poleKernel R (marks i) x := by
  unfold Q H
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold poleKernel
  ring

theorem Q_zero_of_pole_stationarity {ι : Type*} [Fintype ι]
    (marks : ι → ℂ) (w : ι → ℝ) (unit : ∀ i, ‖marks i‖=1)
    {R : ℝ} {x : ℂ} (large : 1<R) (xInside : ‖x‖<R)
    (stationary : ∀ coeff : ℂ, ∑ i, w i*(poleField R coeff x (marks i)/marks i).re=0) :
    Q marks w R x = 0 := by
  let A := Q marks w R x
  have eq := stationary (conj A)
  simp_rw [pole_radial_eq large (unit _) xInside] at eq
  have sumEq : ∑ i, w i*(conj A*poleKernel R (marks i) x).re = (conj A*A).re := by
    rw [← weightedRe, show (conj A*A) = conj A*(∑ i, (w i:ℂ)*poleKernel R (marks i) x) by
      rw [← Q_eq_kernel_sum], Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  exact re_self_zero (sumEq.symm.trans eq)

private theorem poleKernel_hasDerivAt {R : ℝ} {z x : ℂ} (large : 1<R) (unit : ‖z‖=1)
    (xInside : ‖x‖<R) (poleFree : x ≠ z) :
    HasDerivAt (poleKernel R z) (poleKernelPrime R z x) x := by
  obtain ⟨rn,_,sn⟩ := field_denominators large unit xInside
  have zn := unit_ne unit
  have xn : z-x ≠ 0 := sub_ne_zero.mpr poleFree.symm
  have d₁ := (hasDerivAt_const x (1:ℂ)).div
    (((hasDerivAt_id x).const_sub z).const_mul z) (mul_ne_zero zn xn)
  have d₂ := (hasDerivAt_const x (((R:ℂ)^4)⁻¹)).div
    ((((hasDerivAt_id x).div_const ((R:ℂ)^2)).const_sub z).const_mul z)
    (mul_ne_zero zn sn)
  have d : HasDerivAt (poleKernel R z) _ x := d₁.sub d₂
  apply d.congr_deriv
  unfold poleKernelPrime
  simp only [id_eq, zero_mul, one_mul, zero_sub, mul_neg, neg_neg]
  set u := z-x
  set v := z-x/(R:ℂ)^2
  field_simp [rn,zn,xn,sn]

theorem Q_hasDerivAt {ι : Type*} [Fintype ι]
    (marks : ι → ℂ) (w : ι → ℝ) (unit : ∀ i, ‖marks i‖=1)
    {R : ℝ} {x : ℂ} (large : 1<R) (xInside : ‖x‖<R) (poleFree : ∀ i, x ≠ marks i) :
    HasDerivAt (Q marks w R) (∑ i, (w i:ℂ)*poleKernelPrime R (marks i) x) x := by
  have expansion : Q marks w R = fun u => ∑ i, (w i:ℂ)*poleKernel R (marks i) u :=
    funext (Q_eq_kernel_sum marks w R)
  rw [expansion]
  classical
  exact HasDerivAt.fun_sum (fun i _ => (poleKernel_hasDerivAt large (unit i)
    xInside (poleFree i)).const_mul (w i:ℂ))

/-- The double-pole variation forces exactly the derivative Q' to
vanish at the multiple critical point, not an unrelated scalar. -/
theorem Q_deriv_zero_of_double_pole_stationarity {ι : Type*} [Fintype ι]
    (marks : ι → ℂ) (w : ι → ℝ) (unit : ∀ i, ‖marks i‖=1)
    {R : ℝ} {x : ℂ} (large : 1<R) (xInside : ‖x‖<R) (poleFree : ∀ i, x ≠ marks i)
    (stationary : ∀ coeff : ℂ,
      ∑ i, w i*(doublePoleField R coeff x (marks i)/marks i).re=0) :
    deriv (Q marks w R) x = 0 := by
  rw [(Q_hasDerivAt marks w unit large xInside poleFree).deriv]
  let A := ∑ i, (w i:ℂ)*poleKernelPrime R (marks i) x
  have eq := stationary (conj A)
  simp_rw [double_pole_radial_eq large (unit _) xInside] at eq
  have sumEq : ∑ i, w i*(conj A*poleKernelPrime R (marks i) x).re = (conj A*A).re := by
    rw [← weightedRe]
    congr 1
    change _ = conj A*(∑ i, (w i:ℂ)*poleKernelPrime R (marks i) x)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  exact re_self_zero (sumEq.symm.trans eq)

/-- Differentiating the actual pole along a real translation of x
gives the allowed reflected double-pole field in the source. -/
theorem poleField_real_parameter_deriv {R : ℝ} {coeff z x : ℂ}
    (xz : z-x ≠ 0) (safe : (R:ℂ)^2*((R:ℂ)^2-conj x*z) ≠ 0) :
    HasDerivAt (fun t : ℝ => poleField R coeff (x+(t:ℂ)) z)
      (doublePoleField R coeff x z) 0 := by
  let G : ℂ → ℂ := fun t => coeff/(z-(x+t)) -
    conj coeff*z^3/((R:ℂ)^2*((R:ℂ)^2-(conj x+t)*z))
  have dA := (hasDerivAt_const (0:ℂ) coeff).div
    (((hasDerivAt_id (0:ℂ)).const_add x).const_sub z) (by simpa using xz)
  have dB := (hasDerivAt_const (0:ℂ) (conj coeff*z^3)).div
    ((((hasDerivAt_id (0:ℂ)).const_add (conj x)).mul_const z).const_sub ((R:ℂ)^2)
      |>.const_mul ((R:ℂ)^2)) (by simpa using safe)
  have d : HasDerivAt G _ 0 := dA.sub dB
  have e : (fun t : ℝ => poleField R coeff (x+(t:ℂ)) z) = (fun t : ℝ => G (t:ℂ)) := by
    funext t
    simp only [poleField, G, map_add, Complex.conj_ofReal]
  rw [e]
  apply ((d.comp_ofReal) : HasDerivAt (fun t : ℝ => G (t:ℂ)) _ 0).congr_deriv
  unfold doublePoleField
  simp only [id_eq, add_zero, zero_mul, one_mul, zero_sub, mul_neg, neg_neg]
  have rn : (R:ℂ) ≠ 0 := fun e => safe (by simp [e])
  have cn : (R:ℂ)^2-conj x*z ≠ 0 := fun e => safe (by simp [e])
  set a := z-x
  set b := (R:ℂ)^2-conj x*z
  field_simp [rn,cn,xz]

private theorem outer_reflection {R : ℝ} {z : ℂ} (positive : 0 < R) (onCircle : ‖z‖=R) :
    conj z = (R:ℂ)^2/z := by
  have zn : z ≠ 0 := norm_pos_iff.mp (by rw [onCircle]; exact positive)
  apply (eq_div_iff zn).2
  rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, onCircle, Complex.ofReal_pow]

private theorem outer_denominator {R : ℝ} {z x : ℂ}
    (positive : 0 < R) (onCircle : ‖z‖=R) (inside : ‖x‖<R) :
    (R:ℂ)^2-conj x*z ≠ 0 := by
  intro e
  have n := congrArg norm (sub_eq_zero.mp e)
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos positive, norm_mul,
    Complex.norm_conj, onCircle] at n
  exact (mul_lt_mul_of_pos_right inside positive).ne' (by simpa only [pow_two] using n)

theorem diskField_tangent {R : ℝ} {coeff z : ℂ} (positive : 0<R) (onCircle : ‖z‖=R) :
    (diskField R coeff z/z).re=0 := by
  have rn : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr positive.ne'
  have zn : z≠0 := norm_pos_iff.mp (by rw [onCircle]; exact positive)
  have identity : diskField R coeff z/z = coeff/z-conj (coeff/z) := by
    rw [diskField, map_div₀, outer_reflection positive onCircle]
    field_simp [rn,zn]
  rw [identity, Complex.sub_re, Complex.conj_re, sub_self]

theorem poleField_tangent {R : ℝ} {coeff x z : ℂ} (positive : 0<R)
    (onCircle : ‖z‖=R) (inside : ‖x‖<R) :
    (poleField R coeff x z/z).re=0 := by
  have rn : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr positive.ne'
  have zn : z≠0 := norm_pos_iff.mp (by rw [onCircle]; exact positive)
  have dn := outer_denominator positive onCircle inside
  have identity : poleField R coeff x z/z = coeff/(z-x)/z-conj (coeff/(z-x)/z) := by
    simp only [poleField, sub_div, map_div₀, map_sub,
      outer_reflection positive onCircle]
    field_simp [rn,zn,dn]
  rw [identity, Complex.sub_re, Complex.conj_re, sub_self]

theorem doublePoleField_tangent {R : ℝ} {coeff x z : ℂ} (positive : 0<R)
    (onCircle : ‖z‖=R) (inside : ‖x‖<R) :
    (doublePoleField R coeff x z/z).re=0 := by
  have rn : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr positive.ne'
  have zn : z≠0 := norm_pos_iff.mp (by rw [onCircle]; exact positive)
  have dn := outer_denominator positive onCircle inside
  have identity : doublePoleField R coeff x z/z =
      coeff/(z-x)^2/z-conj (coeff/(z-x)^2/z) := by
    simp only [doublePoleField, sub_div, map_div₀, map_pow, map_sub,
      outer_reflection positive onCircle]
    field_simp [rn,zn,dn]
  rw [identity, Complex.sub_re, Complex.conj_re, sub_self]

end
end KiwiLean.R400.FixedStationarityFields
