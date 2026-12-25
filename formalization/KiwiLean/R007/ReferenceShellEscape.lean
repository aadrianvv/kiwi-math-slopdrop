import KiwiLean.R007.MiddleGeometricBudget
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Shell escape for the original unbounded-horizon numerator. All prices are
taken in the supplied finite measure, hence valid after exact lattice pinning
or rare survival. Normalising a shell discrepancy by exp(-ηj) makes the
threshold independent of j, and Markov plus a geometric sum retains D^(-p). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

def overWall {Ω:Type*} (T D η:ℝ) (U:ℝ→Ω→ℝ):Set Ω :=
  {w|∀t∈Icc 0 T,U t w≤D*exp (-η*endDepth T t)}

theorem exit_shell_from_moments {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    {T D η K s:ℝ} (ht:1≤T) (hD:0<D) (hη:0<η) (hK:0≤K) (hs:0≤s) (s1:s<1)
    (U V:ℝ→Ω→ℝ) (X:ℕ→Bool→Ω→ℝ) (p:ℕ)
    (nonneg:∀j b,0≤ᵐ[μ] X j b) (integ:∀j b,Integrable (fun w=>X j b w^p) μ)
    (moment:∀j b,(∫w,X j b w^p ∂μ) ≤ K*s^j)
    (err:∀j b,∀t∈Icc 0 T, ⌊endDepth T t⌋₊=j →
      t∈Icc (shellStart T j b) (shellStart T j b+1) →
      ∀w,U t w-V t w ≤ (exp (-η))^j*X j b w):
    μ.real ({w|∀t∈Icc 0 T,V t w≤0} \ overWall T D η U) ≤
      2*(K/(D*exp (-η))^p)/(1-s) := by
  classical
  let r:=exp (-η)
  have rp:0<r:=exp_pos _
  let Y:=fun (j:ℕ) (b:Bool)=>{w|(D*r)^p≤X j b w^p}
  let H:=fun t w=>V t w≤0 ∧ D*exp (-η*endDepth T t)<U t w
  have sub:{w|∀t∈Icc 0 T,V t w≤0} \ overWall T D η U ⊆deepWitness T 0 H:=by
    rintro w ⟨wv,wu⟩
    change ¬∀t∈Icc 0 T,U t w≤D*exp (-η*endDepth T t) at wu
    push Not at wu
    obtain ⟨t,xt,h⟩:=wu
    exact ⟨t,xt,Nat.zero_le _,wv t xt,h⟩
  have dp:0<D*r:=mul_pos hD rp
  have bpos:0<(D*r)^p:=pow_pos dp _
  apply (measureReal_mono sub (measure_ne_top μ _)).trans
  refine (middle_geometric_budget μ ht hs s1 (div_nonneg hK bpos.le) H Y ?_ ?_).trans_eq ?_
  · intro j _ b t xt jt tb w h
    have low:r^(j+1)≤exp (-η*endDepth T t):=by
      change exp (-η)^(j+1) ≤ _
      rw [←exp_nat_mul];apply exp_le_exp.mpr
      have g:=Nat.lt_floor_add_one (endDepth T t)
      rw [jt] at g
      push_cast; nlinarith [mul_nonneg hη.le (sub_nonneg.mpr g.le)]
    have cost:(D*r)*r^j≤ X j b w*r^j:=calc
      _ = D*r^(j+1):=by rw [pow_succ];ring
      _ ≤ D*exp (-η*endDepth T t):=mul_le_mul_of_nonneg_left low hD.le
      _ ≤ U t w-V t w:=by linarith [h.1,h.2]
      _ ≤ _:=by simpa only [r,mul_comm] using err j b t xt jt tb w
    exact pow_le_pow_left₀ dp.le (le_of_mul_le_mul_right cost (pow_pos rp j)) p
  · intro j _ b
    have mk:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun w=>X j b w^p)
      ((nonneg j b).mono (fun w h=>pow_nonneg h p)) (integ j b) ((D*r)^p)
    have h:μ.real (Y j b)≤(K*s^j)/((D*r)^p):=(le_div_iff₀ bpos).mpr
      (by rw [mul_comm];exact mk.trans (moment j b))
    exact h.trans_eq (by ring)
  · simp only [pow_zero,mul_one,r]
#print axioms exit_shell_from_moments
end KiwiLean.R007.Gaussian
