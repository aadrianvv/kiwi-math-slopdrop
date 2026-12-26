import KiwiLean.R033.OriginalLacunary
import Mathlib.Analysis.SpecificLimits.Normed
/-! Any polynomial conditioning loss is harmless for compact Kac
near-contact at an exponentially small band. This eliminates the need
for a sharp prefix-density exponent in this particular proof step. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology
theorem lacunary_superpoly {k:ℕ} (hk:0<k) {a d s θ:ℝ} (a0:0<a) (d0:0<d)
    (s0:0≤s) (s1:s<1) (t0:0≤θ) (t1:θ<1) (P:ℕ→ℝ) (nn:∀n,0≤P n)
    (H:∀n N:ℕ,k*N≤n→2*s^n<(a/2)*d^(k*N)→P n≤θ^N) (c:ℕ):
    Tendsto (fun n:ℕ=>(n:ℝ)^c*P n) atTop (𝓝 0):=by
  have sp:Tendsto (fun j:ℕ=>s^j) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one s0 s1
  obtain ⟨j,hj⟩:=eventually_atTop.1 ((tendsto_order.1 sp).2 (d^k) (pow_pos d0 _))
  let J:=max j k
  have kj:k≤J:=le_max_right _ _
  have jJ:0<J:=hk.trans_le kj
  have r1:s^J/d^k<1:=(div_lt_one (pow_pos d0 k)).mpr (hj J (le_max_left _ _))
  let m:=fun n:ℕ=>n/J
  have M:Tendsto m atTop atTop:=Nat.tendsto_div_const_atTop jJ.ne'
  have ratio:Tendsto (fun n=>(s^J/d^k)^(m n)) atTop (𝓝 0):=(tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (pow_nonneg s0 _) (pow_pos d0 _).le) r1).comp M
  have band:∀ᶠ n in atTop,P n≤θ^(m n):=by
    filter_upwards [(tendsto_order.1 ratio).2 (a/4) (by linarith only [a0])] with n hn
    have cap:J*m n≤n:=Nat.mul_div_le n J
    apply H n (m n) ((Nat.mul_le_mul_right _ kj).trans cap)
    have sm:s^n≤s^(J*m n):=pow_le_pow_of_le_one s0 s1.le cap
    have dz:0<(d^k)^(m n):=pow_pos (pow_pos d0 _) _
    rw [div_pow] at hn
    have small:=(div_lt_iff₀ dz).mp hn
    rw [pow_mul] at sm ⊢
    linarith only [sm,small]
  have major:Tendsto (fun n:ℕ=>((2*(J:ℝ))^c)*(((m n:ℕ):ℝ)^c*θ^(m n))) atTop (𝓝 0):=by
    have lim:=(tendsto_pow_const_mul_const_pow_of_lt_one c t0 t1).comp M
    simpa only [mul_zero,Function.comp_def] using (tendsto_const_nhds (x:=(2*(J:ℝ))^c)).mul lim
  apply squeeze_zero' (Eventually.of_forall (fun n=>mul_nonneg (by positivity) (nn n))) _ major
  filter_upwards [band,M.eventually (eventually_ge_atTop 1)] with n bn hm
  have lev:n≤(2*J)*m n:=by
    calc n ≤ J*(m n+1):=(Nat.lt_mul_div_succ n jJ).le
         _ ≤ J*(2*m n):=Nat.mul_le_mul_left J (by omega)
         _ = _ :=by ring
  have realN:(n:ℝ)≤(2*(J:ℝ))*(m n:ℝ):=by exact_mod_cast lev
  calc (n:ℝ)^c*P n ≤ ((2*(J:ℝ))*(m n:ℝ))^c*θ^(m n):=
          mul_le_mul (pow_le_pow_left₀ (by positivity) realN _) bn (nn n) (by positivity)
       _ = _ :=by rw [mul_pow];ring

theorem kac_contact_superpolynomial {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c))
    (X:ℕ→Ω→ℝ) (ind:iIndepFun X μ) (iid:∀i,HasLaw (X i) ν μ)
    (I:Set ℝ) (hI:IsCompact I) {d r s:ℝ} (d0:0<d) (dr:d≤r) (r1:r<1)
    (rng:∀x∈I,d≤|x| ∧ |x|≤r) (s0:0≤s) (s1:s<1) (c:ℕ):
    Tendsto (fun n:ℕ=>(n:ℝ)^c*μ.real {ω|(∀x∈I,-s^n≤(kac n (fun i=>X i ω)).eval x)∧
      ∃x∈I,(kac n (fun i=>X i ω)).eval x≤s^n}) atTop (𝓝 0):=by
  obtain ⟨k,hk,_,a,θ,ha,hθ,θ1,P⟩:=kac_exponential_contact ν nc X ind iid (d0.le.trans dr) r1
  apply lacunary_superpoly hk ha d0 s0 s1 hθ.le θ1 _ (fun n=>measureReal_nonneg)
  exact fun n N nN gap=>P N n nN I hI d0.le dr rng gap
#print axioms kac_contact_superpolynomial
end KiwiLean.R033
