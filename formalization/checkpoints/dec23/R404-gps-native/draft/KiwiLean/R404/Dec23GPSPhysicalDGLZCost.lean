import KiwiLean.R404.Dec23GPSStaticMixedWord
import KiwiLean.R404.Dec23GPSMixedShell
import KiwiLean.R404.Dec23GPSContinuousScales
import KiwiLean.R404.Dec23GPSUnmarkedWordClip

/-! No variable-inner sharp four-arm power or gluing is assumed. The only
unmarked disk inputs are a *fixed inner scale* mixed 4-arm upper bound
with exponent 5/4 and the weaker moving-inner upper bound with exponent 1.
Both are ordinary critical connection probabilities, not colored wildcard
or nearcritical processes. The clipping uses actual hex faces. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks PolyClip GPSScale

structure UnmarkedMixedFour (D:ℝ→Set Site) (N:ℕ) : Prop where
  start:1≤N
  fixed:∀u:ℝ,(N:ℝ)≤u→∃M≥0,∀v:ℝ,2*u≤v→PhysicalArm.weight D half 4 u v≤M*(u/v)^(5/4:ℝ)
  coarse:∃M≥0,∀u v:ℝ,(N:ℝ)≤u→2*u≤v→PhysicalArm.weight D half 4 u v≤M*(u/v)

theorem mixed_static_costs {D:ℝ→Set Site} {B:ℝ} {N:ℕ}
    (disks:PhysicalArm.DiskMasks D B) (P:UnmarkedMixedFour D N):
    ∃A≥0,∃B'≥0,(∀t:ℕ,4<t→(siteLaw half).real (staticEvent 4 t)≤A*(4/(t:ℝ))^(5/4:ℝ)) ∧
      (∀s t:ℕ,1≤s→s<t→(siteLaw half).real (staticEvent s t)≤B'*((s:ℝ)/(t:ℝ))):=by
  let k:=padding B
  let u:=fun s:ℕ=>k*((2*N*s:ℕ):ℝ)
  let L:=2*(4*(N:ℝ)*k)^2
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  have n0:0≤(N:ℝ):=by positivity
  have scale (s:ℕ) (s1:1≤s):(N:ℝ)≤u s:=by
    dsimp [u];push_cast
    have H:=mul_le_mul (show 1≤k by linarith only [k8]) (show (1:ℝ)≤s by exact_mod_cast s1) (by norm_num) (by linarith only [k8])
    nlinarith only [mul_le_mul_of_nonneg_left H n0,n0]
  obtain ⟨A,a0,mic⟩:=P.fixed _ (scale 4 (by decide))
  obtain ⟨W,w0,mac⟩:=P.coarse
  refine ⟨max 1 A*L^(5/4:ℝ),by dsimp [L];positivity,max 1 W*L,by dsimp [L];positivity,?_,?_⟩
  · intro t h
    exact clipped_disk_cost disks P.start (by norm_num) a0 (by decide) h mic
  · intro s t hs st
    have power:∀v:ℝ,2*u s≤v→PhysicalArm.weight D half 4 (u s) v≤W*(u s/v)^(1:ℝ):=by
      intro v sep;simpa only [Real.rpow_one] using mac (u s) v (scale s hs) sep
    simpa only [Real.rpow_one] using clipped_disk_cost disks P.start (by norm_num : (0:ℝ)≤1) w0 hs st power

theorem dyadic_mixed_constants {D:ℝ→Set Site} {B:ℝ} {N:ℕ}
    (disks:PhysicalArm.DiskMasks D B) (P:UnmarkedMixedFour D N):
    ∃A:ℝ,1≤A ∧ 25*alpha^8≤A ∧ alpha^5≤2*A ∧ ∀i j:ℕ,i+5<j→
      (siteLaw half).real (staticEvent (4*2^i) (2^(j-3)))≤A*((rowBase 2 alpha i)^i/(rowBase 2 alpha i)^j):=by
  obtain ⟨C,c0,W,w0,rooted,rough⟩:=mixed_static_costs disks P
  let A:=max 1 (max (25*alpha^8) (max (C*(32:ℝ)^(5/4:ℝ)) (W*32)))
  obtain ⟨a1,_,_,_⟩:=choices
  have ap:0<alpha:=zero_lt_one.trans_le a1
  have am:25*alpha^8≤A:=(le_max_left _ _).trans (le_max_right _ _)
  have st:alpha^5≤alpha^8:=pow_le_pow_right₀ a1 (by decide)
  refine ⟨A,le_max_left _ _,am,by nlinarith only [st,am,pow_nonneg ap.le 8],?_⟩
  intro i j width
  have H:=Nat.pow_lt_pow_right (by decide : 1<2) (show i+2<j-3 by omega)
  have gap:4*2^i<2^(j-3):=by rwa [pow_add,mul_comm (2^i)] at H
  have e:((4*2^i:ℕ):ℝ)/((2^(j-3):ℕ):ℝ)=32*((2:ℕ)^i:ℝ)/((2:ℕ)^j:ℝ):=by
    have eq:((2:ℕ)^j:ℝ)=((2:ℕ)^(j-3):ℝ)*8:=by
      conv_lhs=>rw [show j=(j-3)+3 by omega,pow_add]
      push_cast;ring
    rw [eq];push_cast;field_simp;ring
  by_cases z:i=0
  · subst i
    simp only [pow_zero,mul_one,Nat.cast_ofNat] at gap e ⊢
    have R:=rooted _ gap
    rw [e,Real.div_rpow (by norm_num) (by positivity),Real.mul_rpow (by norm_num : (0:ℝ)≤32) (by norm_num)] at R
    have ca:C*(32:ℝ)^(5/4:ℝ)≤A:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have l:=mul_le_mul_of_nonneg_right ca (show 0≤1/alpha^j by positivity)
    rw [alpha,dyadic_rpow] at l
    change _≤A*(1/alpha^j);rw [alpha,dyadic_rpow]
    simp only [Real.one_rpow,one_mul,mul_one] at R
    exact R.trans (by linarith only [l])
  · have R:=rough _ _ (by have:=Nat.one_le_pow i 2 (by decide);omega : 1≤4*2^i) gap
    rw [e] at R
    have wa:W*32≤A:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have b:=mul_le_mul_of_nonneg_right wa (show 0≤(2:ℝ)^i/(2:ℝ)^j by positivity)
    simp only [rowBase,ite_eq_right z]
    push_cast at R
    exact R.trans (by linarith only [b])

#print axioms dyadic_mixed_constants
end KiwiLean.R404.Triangular.GPSLocal
