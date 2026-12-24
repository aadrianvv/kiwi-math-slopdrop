import KiwiLean.R404.MomentWindow

/-! # It suffices to compare separated probes at rational predecessor pairs -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

def value (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (t : ℝ) (i : ℕ) :=
  ENNReal.ofReal (probe e γ S B D k t i)

def apart (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (η t : ℝ) (i : ℕ) :=
  ENNReal.ofReal (spacedProbe e γ S B D k η t i)

def ProbeTest (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) : Prop :=
  ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∃ᶠ η in 𝓝[>] (0:ℝ),
    limsup (apart e γ S B D k η t) atTop ≤ liminf (apart e γ S B D k η u) atTop

theorem probe_nn (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (t : ℝ) (i : ℕ) :
    0 ≤ probe e γ S B D k t i :=
  mul_nonneg (pow_nonneg (factor_pos i).le _) (expand_nn (majorant_prob _ _) _ _)

theorem apart_le (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (η t : ℝ) (i : ℕ) :
    apart e γ S B D k η t i ≤ value e γ S B D k t i :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (thin_le (majorant_prob _ _) _ _ _).2
    (pow_nonneg (factor_pos i).le _))

theorem value_mono (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) :
    MonotoneOn (value e γ S B D k) (Ioo 0 1) := by
  intro t ht u hu le i
  have sub : guard S B γ t i ⊆ guard S B γ u i := by
    unfold guard
    rw [test_preimage,test_preimage]
    exact preimage_mono (preimage_mono (monotone_tests S ht hu le))
  apply ENNReal.ofReal_le_ofReal
  let R := meshRadius i
  let W := support ⌊γ*R⌋₊ D
  let n := microRadius e R
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (factor_pos i).le k)
  rw [expand_integral _ _ (guard_meas S B γ t i),expand_integral _ _ (guard_meas S B γ u i)]
  exact setIntegral_mono_set (pool_int W n k).integrableOn
    (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun _ h => ⟨sub h.1,h.2⟩)

theorem value_compared {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e γ : ℝ} (ep : 0 < e) (gp : 0 < γ) {S : Finset Index} {B D : Finset Site}
    {k : ℕ} (test : ProbeTest e γ S B D k) : compared (value e γ S B D k) := by
  obtain ⟨C,_,win⟩ := window dp order ep gp D
  intro t u tp tu u1
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos fin
  let δ : ℝ≥0∞ := (ε:ℝ≥0∞)/2
  have dp' : 0 < δ := ENNReal.half_pos (by positivity)
  have dn : δ ≠ ∞ := by unfold δ;finiteness
  let err := fun η : ℝ => (k:ℝ)*k*(9*η^(3/4:ℝ))*(C^k*k.factorial)
  have small : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have cont : ContinuousAt err 0 := by unfold err;fun_prop (disch:=norm_num)
    simpa [err,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)] using
      cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨η,cmp,cost,hp,h1⟩ := ((test t u tp tu u1).and_eventually
    ((small.eventually_lt_const (ENNReal.toReal_pos dp'.ne' dn)).and
      ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
        ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)))).exists
  have upper : limsup (apart e γ S B D k η t) atTop < liminf (value e γ S B D k u) atTop + δ :=
    (cmp.trans (liminf_le_liminf (Eventually.of_forall (apart_le e γ S B D k η u)))).trans_lt
      (ENNReal.lt_add_right fin.ne dp'.ne')
  refine limsup_le_of_le (h:=?_)
  filter_upwards [win,mesh_big.eventually (eventually_ge_atTop (1/η)),
    eventually_lt_of_limsup_lt upper] with i h big bound
  have one : 1 ≤ η*meshRadius i := by rw [mul_comm];exact (div_le_iff₀ hp).mp big
  have price := ((h S B k t).2 η hp h1 one).trans cost.le
  apply (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp price)).trans
  apply ENNReal.ofReal_add_le.trans
  rw [ENNReal.ofReal_toReal dn]
  exact (add_le_add bound.le le_rfl).trans_eq (by rw [add_assoc,show δ+δ=ε by exact ENNReal.add_halves _])

#print axioms value_compared
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
