import KiwiLean.R398.ArmMeasure
import KiwiLean.R398.ArmRadius
import KiwiLean.R398.SummableRatios

/-!
# Absolute normalization from comparable-radius site probabilities

The input here is the quantitative two-domain estimate (19), not the
existence of a lattice prefactor. Digital disks supply a reference at
every large real scale. The positive constant is constructed as the
exponential of a Cauchy limit, with no change in the power rate.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Filter Real Set
open scoped Topology
noncomputable section

def weight (U : Set Site) := radius U ^ armExponent * armProb U

def RatioPower (η : ℝ) : Prop :=
  ∃ K R₀ : ℝ, 0 < K ∧ ∀ U V : Set Site, Domain U → Domain V → R₀ ≤ radius U →
    radius U / 3 ≤ radius V → radius V ≤ 3 * radius U →
      |weight U / weight V - 1| ≤ K * radius U ^ (-η)

def UniformPrefactor (c η : ℝ) : Prop :=
  ∃ K R₀ : ℝ, 0 < K ∧ ∀ U : Set Site, Domain U → R₀ ≤ radius U →
    |weight U - c| ≤ K * radius U ^ (-η)

def DiskPrefactor (c η : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop,
    |r ^ armExponent * diskProb r - c| ≤ K * r ^ (-η)

theorem weight_pos {U : Set Site} (dom : Domain U) (rp : 0 < radius U) : 0 < weight U :=
  mul_pos (rpow_pos_of_pos rp _) (arm_pos dom)

private theorem small_error {K η ε : ℝ} (ep : 0 < η) (pos : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, K * r^(-η) ≤ ε := by
  have t : Tendsto (fun r : ℝ => K*r^(-η)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ep).const_mul K
  exact t.eventually (ge_mem_nhds pos)

theorem lower_scale {η r R : ℝ} (ep : 0 < η) (rp : 0 < r) (rr : r/2 ≤ R) :
    R^(-η) ≤ (1/2:ℝ)^(-η)*r^(-η) := by
  rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) rp.le]
  exact rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

private theorem disk_steps {η K R₀ : ℝ} (ep : 0 < η) (kp : 0 < K)
    (step : ∀ U V : Set Site, Domain U → Domain V → R₀ ≤ radius U →
      radius U / 3 ≤ radius V → radius V ≤ 3 * radius U →
        |weight U / weight V - 1| ≤ K * radius U ^ (-η)) :
    ∀ᶠ r : ℝ in atTop, ∀ s ∈ Set.Icc r (2*r),
      |log (weight (disk r)) - log (weight (disk s))| ≤
        (2*K*(1/2:ℝ)^(-η)) * r^(-η) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (small_error (K := K) ep (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (R₀+1),
    eventually_ge_atTop (N+1)] with r hi big large s hs
  obtain ⟨lo,up⟩ := hs
  have rp : 1 < r := by linarith
  have sp := rp.trans_le lo
  have dr := disk_domain (zero_lt_one.trans rp).le
  have ds := disk_domain (zero_lt_one.trans sp).le
  obtain ⟨rl,ru⟩ := radius_disk rp
  obtain ⟨sl,su⟩ := radius_disk sp
  have bound := step _ _ dr ds (by linarith) (by linarith) (by linarith)
  have change := log_ratio (weight_pos dr (by linarith)) (weight_pos ds (by linarith))
    (hN _ (by linarith)) bound
  have one := lower_scale ep (zero_lt_one.trans rp) (show r/2 ≤ radius (disk r) by linarith)
  linarith only [change,mul_le_mul_of_nonneg_left one kp.le]

theorem uniform_of_ratio {η : ℝ} (ep : 0 < η) (ratio : RatioPower η) :
    ∃ c : ℝ, 0 < c ∧ UniformPrefactor c η := by
  obtain ⟨K,R₀,kp,step⟩ := ratio
  obtain ⟨L,B,bp,lim⟩ := summable_steps (g := fun r => log (weight (disk r)))
    (by positivity) ep (disk_steps ep kp step)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.and
    ((small_error (K := K) ep (by norm_num : (0:ℝ) < 1/2)).and
      (small_error (K := 2*K+B) ep zero_lt_one)))
  refine ⟨exp L,exp_pos _,2*exp L*(2*K+B),max (max R₀ N) 4,by positivity,?_⟩
  intro U dom big
  obtain ⟨big,high⟩ := max_le_iff.mp big
  obtain ⟨start,large⟩ := max_le_iff.mp big
  obtain ⟨limit,tiny,one⟩ := hN _ large
  let r := radius U
  have rp : 1 < r := by unfold r;linarith
  have dr := disk_domain (zero_lt_one.trans rp).le
  obtain ⟨rl,ru⟩ := radius_disk rp
  have bound := step U _ dom dr start (by change r/3 ≤ _;linarith) (by change _ ≤ 3*r;linarith)
  have pp := weight_pos dom (zero_lt_one.trans rp)
  have change := log_ratio pp (weight_pos dr (by linarith)) tiny bound
  have h : |log (weight U)-L| ≤ (2*K+B)*r^(-η) :=
    (abs_sub_le _ (log (weight (disk r))) _).trans (by linarith only [change,limit])
  rw [mul_assoc (2*exp L)]
  exact exp_ratio pp one h

end
end KiwiLean.R398.Arm
