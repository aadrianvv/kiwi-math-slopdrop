import KiwiLean.R398.CardyRadialCube

/-!
# Continuous extension and the radial one-third estimate

The cubic reparametrization gives a uniform Cauchy family on the
closed disk. Its limit is the primitive itself in the open disk.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {d F : ℂ → ℂ} {K : ℝ}

def extend (F : ℂ → ℂ) (z : ℂ) : ℂ := limUnder (𝓝[>] (0:ℝ)) (fun t => F (shrink z t))

theorem eventually_positive : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0:ℝ) 1 :=
  Ioc_mem_nhdsGT zero_lt_one

theorem Growth.cauchy (grow : Growth d K) (df : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (d z) z) :
    UniformCauchySeqOn (fun t z => F (shrink z t)) (𝓝[>] (0:ℝ)) (closedBall 0 1) := by
  intro u hu
  obtain ⟨ε,ep,sub⟩ := Metric.mem_uniformity_dist.mp hu
  have pos := mul_pos (by norm_num : (0:ℝ) < 3) grow.positive
  have dpos := div_pos ep pos
  have tiny : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0:ℝ) 1 ∧ t < ε/(3*K) :=
    eventually_positive.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds dpos))
  filter_upwards [tiny.prod_mk tiny] with p hp
  intro z hz
  apply sub
  refine (grow.radial df hz hp.2.1 hp.1.1).trans_lt ?_
  rw [mul_comm,← lt_div_iff₀ pos,abs_lt]
  constructor <;> linarith only [hp.1.1.1,hp.1.2,hp.2.1.1,hp.2.2]

theorem Growth.limit (grow : Growth d K) (df : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (d z) z)
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) :
    Tendsto (fun t => F (shrink z t)) (𝓝[>] 0) (𝓝 (extend F z)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp ((grow.cauchy df).cauchy_map hz))

theorem Growth.continuous (grow : Growth d K) (df : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (d z) z) :
    ContinuousOn (extend F) (closedBall 0 1) := by
  have con : ContinuousOn F (ball 0 1) := fun z hz => (df z hz).continuousAt.continuousWithinAt
  have unif := (grow.cauchy df).tendstoUniformlyOn_of_tendsto
    (f := extend F) (fun _ hz => grow.limit df hz)
  apply unif.continuousOn
  exact (eventually_positive.mono fun t ht => con.comp
    (f := fun z => shrink z t) (by unfold shrink;fun_prop) (fun _ hz => shrink_inside hz ht)).frequently

theorem extend_eq (df : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (d z) z)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : extend F z = F z := by
  have lt : Tendsto (shrink z) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (shrink z) := by unfold shrink;fun_prop
    simpa [shrink] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact ((df z hz).continuousAt.tendsto.comp lt).limUnder_eq

theorem extend_deriv (df : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (d z) z)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : HasDerivAt (extend F) (d z) z :=
  (df _ hz).congr_of_eventuallyEq ((isOpen_ball.eventually_mem hz).mono
    (fun _ hy => extend_eq df hy))

theorem Growth.radial_bound (grow : Growth d K) (df : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (d z) z)
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    dist (extend F (shrink z s)) (extend F z) ≤ 3*K*s := by
  rw [extend_eq df (shrink_inside hz hs)]
  have left := (tendsto_const_nhds (x := F (shrink z s))).dist (grow.limit df hz)
  have lim : Tendsto (fun t : ℝ => 3*K*|s-t|) (𝓝[>] 0) (𝓝 (3*K*s)) := by
    have hc : Continuous (fun t : ℝ => 3*K*|s-t|) := by fun_prop
    simpa only [sub_zero,abs_of_pos hs.1] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact le_of_tendsto_of_tendsto left lim (eventually_positive.mono
    fun _ ht => grow.radial df hz ht hs)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
