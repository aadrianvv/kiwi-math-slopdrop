import KiwiLean.R404.Dec23NolinOneScalePhysical
import Mathlib.Analysis.Complex.ExponentialBounds
/-! An independent route from one measured near-critical slice to the
entire physical exterior. It requires only a single fixed-quad limit
below one percent at ONE negative normalized bias. It does not assume
finiteness/comparability of any crossing length, lower bulk pivotal
estimate, a weak limit uniform in parameters, or off-critical decay. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology

private theorem scale3_seed (p:Icc (0:ℝ) 1) {n:ℕ}(np:0<n)(small:easyCross p n≤1/100):
    81*easyCross p (8*n+7) ≤ exp (-1) := by
  have step (k:ℕ)(kp:0<k){a:ℝ}(_a0:0≤a)(h:81*easyCross p k≤a) : 81*easyCross p (2*k+1)≤a^2 := by
    have old:=easy_cross_square p kp (m:=2*k+1) le_rfl (by omega)
    have nonneg:0≤81*easyCross p k:=mul_nonneg (by norm_num) measureReal_nonneg
    have v:=pow_le_pow_left₀ nonneg h 2
    nlinarith only [old,v]
  have h1:=step n np (a:=81/100) (by norm_num) (by linarith only [small])
  have h2:=step (2*n+1) (by omega) (by positivity) h1
  have h3:=step (2*(2*n+1)+1) (by omega) (by positivity) h2
  rw [show 8*n+7=2*(2*(2*n+1)+1)+1 by omega]
  apply h3.trans
  rw [exp_neg,←one_div];apply (le_div_iff₀ (exp_pos 1)).mpr
  linarith only [Real.exp_one_lt_three]

theorem near_seed_of_one_slice (q:ℕ→Icc (0:ℝ) 1) {lam:ℝ}(lp:0<lam)
    (rate:∀ᶠ n:ℕ in atTop,((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)≤lam)
    (one:∀ᶠ n:ℕ in atTop,easyCross (q n) n≤1/100) : NearEasySeed := by
  obtain ⟨N,hn⟩:=eventually_atTop.1 (rate.and one)
  let A:=lam^(4/3:ℝ)
  have Ap:0<A:=Real.rpow_pos_of_pos lp _
  let K:=8*(A+(N:ℝ)+3)
  have Kp:0<K:=by dsimp[K];positivity
  refine ⟨1,K,by norm_num,Kp,?_⟩
  intro p pc _near
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun he=>pc (Subtype.ext he)))
  have gap:(critical:ℝ)-(minority p:ℝ)=δ := by
    rw [minority_formula];change 1/2-(1/2-δ)=δ;ring
  let r:=referenceRadius p
  have rp:1≤r:=referenceRadius_ge_one p (fun e=>pc (Subtype.ext e))
  have rp0:0<r:=zero_lt_one.trans_le rp
  let n:=⌈A*r⌉₊+N+1
  have np:0<n:=by dsimp[n];omega
  have nN:N≤n:=by dsimp[n];omega
  have floor:A*r ≤ (n:ℝ) := by
    have t:=Nat.le_ceil (A*r)
    dsimp[n];push_cast;linarith only [t,Nat.cast_nonneg (α:=ℝ) N]
  have ceil:(n:ℝ)≤A*r+N+2:=by
    have t:=Nat.ceil_lt_add_one (mul_pos Ap rp0).le
    dsimp[n];push_cast;linarith only [t]
  have rhalf:r^(3/4:ℝ)=δ⁻¹:=by
    change (δ^(-(4/3:ℝ)))^(3/4:ℝ)=δ⁻¹
    rw [←Real.rpow_mul dp.le];norm_num;rw [Real.rpow_neg dp.le,Real.rpow_one]
  have Ahalf:A^(3/4:ℝ)=lam:=by
    dsimp[A];rw [←Real.rpow_mul lp.le];norm_num
  have enough:lam ≤ δ*(n:ℝ)^(3/4:ℝ) := by
    have cut:=Real.rpow_le_rpow (mul_pos Ap rp0).le floor (by norm_num : (0:ℝ)≤3/4)
    rw [Real.mul_rpow Ap.le rp0.le,Ahalf,rhalf] at cut
    calc lam = δ*(lam*δ⁻¹) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left cut dp.le
  obtain ⟨cost,low⟩:=hn n nN
  have npos:0<(n:ℝ):=by exact_mod_cast np
  have cm:minority p ≤ q n := by
    have h:=le_of_mul_le_mul_right (cost.trans enough) (Real.rpow_pos_of_pos npos _)
    change (minority p:ℝ)≤(q n:ℝ)
    linarith only [gap,h]
  have upper: easyCross (minority p) n ≤ easyCross (q n) n := siteLaw_real_mono_of_increasing cm
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
    (upper_increasing (upper_horizontalRect 0 0 n (2*n)))
  have ub:(n:ℝ)≤(A+N+2)*r:=by
    have t:((N:ℝ)+2)≤((N:ℝ)+2)*r:=le_mul_of_one_le_right (by positivity) rp
    nlinarith only [ceil,t]
  refine ⟨8*n+7,by omega,?_,scale3_seed _ np (upper.trans low)⟩
  push_cast
  dsimp[K]
  nlinarith only [ub,rp]

theorem exterior_from_one_time_one_quad (q:ℕ→Icc (0:ℝ) 1){lam a:ℝ}
    (scale:Tendsto (fun n:ℕ=>((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)) atTop (𝓝 lam))
    (weak:Tendsto (fun n:ℕ=>easyCross (q n) n) atTop (𝓝 a))(rare:a<1/100) :
    OffCriticalCrossingDecay := by
  let Λ:=max 1 (lam+1)
  have Λp:0<Λ:=zero_lt_one.trans_le (le_max_left _ _)
  have gt:lam<Λ := (lt_add_one lam).trans_le (le_max_right _ _)
  exact outside_decay_from_one_measured_scale (near_seed_of_one_slice q Λp
    ((scale.eventually (eventually_lt_nhds gt)).mono (fun _ h=>h.le))
    ((weak.eventually (eventually_lt_nhds rare)).mono (fun _ h=>h.le)))

#print axioms scale3_seed
#print axioms near_seed_of_one_slice
#print axioms exterior_from_one_time_one_quad
end KiwiLean.R404.Triangular.Nolin