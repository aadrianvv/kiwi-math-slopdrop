import KiwiLean.R404.MomentComparison
import KiwiLean.R404.CutoffLaplaceLimit

/-! # Reduction of the near-critical snapshot to separated critical probes

Only finitely many distinct critical four-arm sites are tested at a
time. Ordered comparisons at positive separation suffice, with the
separation allowed to depend on the probe and moment order. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

theorem mixed_limit {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e γ : ℝ} (ep : 0 < e) (gp : 0 < γ) {S : Finset Index} {B D : Finset Site}
    {t : ℝ} (conv : ∀ k : ℕ, ∃ p, Tendsto (value e γ S B D k t) atTop (𝓝 p)) :
    ∃ ν : FiniteMeasure ℝ, Tendsto (mixed e γ S B D t) atTop (𝓝 ν) := by
  obtain ⟨C,c1,win⟩ := window dp order ep gp D
  have fact : ∀ᶠ i in atTop, FactorialMomentBudget (mixed e γ S B D t i:Measure ℝ) C := by
    filter_upwards [win] with i h
    refine ⟨mixed_nonnegative ..,mixed_integrable e γ S B D t i,?_⟩
    intro k
    rw [mixed_identity]
    exact (h S B k t).1.trans (mul_le_mul (pow_le_pow_right₀ c1 (Nat.le_succ k))
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))) (Nat.cast_nonneg _)
      (pow_nonneg (zero_le_one.trans c1) _))
  have mom (k : ℕ) : ∃ a : ℝ, ∀ _j : Unit,
      Tendsto (fun i => ∫ x, x^k ∂(mixed e γ S B D t i:Measure ℝ)) atTop (𝓝 a) := by
    obtain ⟨p,hp⟩ := conv k
    have bd : p ≤ ENNReal.ofReal (C^k*k.factorial) := le_of_tendsto hp
      (win.mono fun _ h => ENNReal.ofReal_le_ofReal (h S B k t).1)
    have ht := (ENNReal.tendsto_toReal (bd.trans_lt ENNReal.ofReal_lt_top).ne).comp hp
    refine ⟨_,fun _ => ht.congr (fun i => ?_)⟩
    rw [mixed_identity,Function.comp_apply,value,ENNReal.toReal_ofReal (probe_nn ..)]
  obtain ⟨ν,_,weak⟩ := weak_tendsto_of_common_factorial_moments atTop
    (fun _ : Unit => mixed e γ S B D t) (zero_lt_one.trans_le c1) (fun _ => fact) mom
  exact ⟨ν,weak ()⟩

theorem laplace_of_probes {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e γ : ℝ} (ep : 0 < e) (gp : 0 < γ) {S : Finset Index} {B D : Finset Site}
    (input : ∀ k : ℕ, ProbeTest e γ S B D k) : compared (laplace e γ S B D) := by
  intro t u tp tu u1
  have tp' : (0:ℝ) < t := by exact_mod_cast tp
  have tu' : (t:ℝ) < u := by exact_mod_cast tu
  have u1' : (u:ℝ) < 1 := by exact_mod_cast u1
  have count : (⋃ k : ℕ, jumps (value e γ S B D k)).Countable :=
    countable_iUnion fun k =>
      countable_jumps (value_compared dp order ep gp (input k)) (value_mono ..)
  have miss : ¬ Ioo (t:ℝ) u ⊆ ⋃ k : ℕ, jumps (value e γ S B D k) :=
    fun h => not_le.mpr tu' (Cardinal.Real.Ioo_countable_iff.mp (count.mono h))
  obtain ⟨v,⟨tv,vu⟩,out⟩ := Set.not_subset.mp miss
  have hv : v ∈ Ioo (0:ℝ) 1 := ⟨tp'.trans tv,vu.trans u1'⟩
  have conv (k : ℕ) : ∃ p, Tendsto (value e γ S B D k v) atTop (𝓝 p) := by
    refine ⟨_,tendsto_of_liminf_eq_limsup rfl (le_antisymm ?_ (liminf_le_limsup ..))⟩
    exact not_lt.mp fun lt => out (mem_iUnion.mpr ⟨k,hv,lt⟩)
  obtain ⟨ν,weak⟩ := mixed_limit dp order ep gp conv
  have obs := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp weak laplaceTest
  have hp : Tendsto (laplace e γ S B D v) atTop
      (𝓝 (ENNReal.ofReal (∫ x, laplaceTest x ∂(ν:Measure ℝ)))) :=
    ENNReal.tendsto_ofReal (obs.congr (laplace_identity e γ S B D v))
  have lo := laplace_mono e γ S B D ⟨tp',tu'.trans u1'⟩ hv tv.le
  have hi := laplace_mono e γ S B D hv ⟨tp'.trans tu',u1'⟩ vu.le
  exact (limsup_le_limsup (Eventually.of_forall lo)).trans ((hp.limsup_eq.trans_le hp.liminf_eq.symm.le).trans
    (liminf_le_liminf (Eventually.of_forall hi)))

def SeparatedTests (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ B D : Finset Site, ∀ k : ℕ, ProbeTest e γ S B D k

theorem snapshot_of_separated {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), SeparatedTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  apply snapshot_of_laplace dp order
  refine (input.and_eventually self_mem_nhdsWithin).mono fun e h S => ?_
  exact ((h.1 S).and_eventually self_mem_nhdsWithin).mono fun γ g B D =>
    laplace_of_probes dp order h.2 g.2 (g.1 B D)

#print axioms mixed_limit
#print axioms snapshot_of_separated
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
