import KiwiLean.R404.Dec24ShapeBadMass
import KiwiLean.R404.TriangularTerminalRecords

/-! K1613: one marked terminal shell directly costs its true L² energy
times the square root of the unmarked Fisher shortage. This is a uniform
operator bound on all finite signed/complex spatial tests; the price is
not the number of tuples. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology BigOperators

def markedPos {m : ℕ} (L : Finset (Fin m → Site)) (w : (Fin m → Site) → ℂ) : Config → ℝ :=
  shapePoly L (fun x => ‖w x‖)
def markedTerminal (r : ℝ) : Set Config := finiteShell (terminalShell clusterRadius r) clusterVolume
def markedEnergy (p : Set.Icc (0:ℝ) 1) (r : ℝ) {m : ℕ} (L : Finset (Fin m → Site))
    (w : (Fin m → Site) → ℂ) : ℝ := Real.sqrt (∫ ω in markedTerminal r, (markedPos L w ω)^2 ∂siteLaw p)
def markedCF (p : Set.Icc (0:ℝ) 1) (r : ℝ) {m : ℕ} (L : Finset (Fin m → Site))
    (w : (Fin m → Site) → ℂ) (θ : ℝ) : ℂ :=
  ∫ ω in markedTerminal r, shapePoly L w ω * shapePhase θ ω ∂siteLaw p

theorem markedPos_memLp (p : Set.Icc (0:ℝ) 1) {m : ℕ} (L : Finset (Fin m → Site))
    (w : (Fin m → Site) → ℂ) : MemLp (markedPos L w) (ENNReal.ofReal 2) (siteLaw p) := by
  apply MemLp.of_bound (integrable_shapePoly L (fun x => ‖w x‖) (siteLaw p)).aestronglyMeasurable
    (∑ x∈L, ‖w x‖)
  apply ae_of_all; intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (shapePoly_pos L w ω)]
  apply Finset.sum_le_sum
  intro x _
  by_cases e : ω ∈ jointOrigin x
  · rw [indicator_of_mem e]
  · rw [indicator_of_notMem e]; exact norm_nonneg _

theorem markedCF_norm_small (p : Set.Icc (0:ℝ) 1) (r : ℝ) {m : ℕ} (L : Finset (Fin m → Site))
    (w : (Fin m → Site) → ℂ) (θ : ℝ) :
    ‖markedCF p r L w θ‖ ≤ markedEnergy p r L w * Real.sqrt ((siteLaw p).real (markedTerminal r)) := by
  have raw : ‖markedCF p r L w θ‖ ≤ ∫ ω in markedTerminal r, markedPos L w ω ∂siteLaw p := by
    have H := norm_integral_le_integral_norm (μ:=(siteLaw p).restrict (markedTerminal r))
      (fun ω => shapePoly L w ω * shapePhase θ ω)
    apply H.trans
    apply integral_mono_ae (integrable_shapeFourier L w p θ).norm.integrableOn
      (integrable_shapePoly L (fun x => ‖w x‖) (siteLaw p)).integrableOn
    apply ae_of_all; intro ω
    change ‖shapePoly L w ω * shapePhase θ ω‖ ≤ shapePoly L (fun x => ‖w x‖) ω
    rw [norm_mul,show ‖shapePhase θ ω‖=1 from norm_latticePhase ..,mul_one]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum; intro x _
    by_cases h : ω ∈ jointOrigin x
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  exact raw.trans (actual_bad_cauchy (Set.Subset.rfl (s:=markedTerminal r)) (shapePoly_pos L w) (markedPos_memLp p L w))

namespace ReservoirExploration
variable {M : Type*} {r : ℕ} (X : ReservoirExploration r M)
theorem terminal_marked_energy [Countable M] (hr : 0<r) (p : Set.Icc (0:ℝ) 1)
    {m : ℕ} (L : Finset (Fin m → Site)) (w : (Fin m → Site) → ℂ) (θ B : ℝ) {κ : ℝ} (kp : 0≤κ)
    (gap : ∀ i : X.TerminalCode, ∀z∈i.2.1, ‖∫ bits, latticePhase θ ((X.terminalLayout i).wiredMass z bits)
      ∂(X.terminalLayout i).interiorLaw z p‖ ≤ Real.exp (-κ)) :
    ‖markedCF p r L w θ‖ ≤ markedEnergy p r L w *
      (Real.sqrt ((siteLaw p).real ((X.terminalPartition hr p).badEvent B)) +
       Real.sqrt ((siteLaw p).real (markedTerminal r))*Real.exp (κ*(m:ℝ))*Real.exp (-(κ*B))) := by
  let T := ⋃ i : {k : X.TerminalCode // k.2.1.card < ⌈B⌉₊}, X.terminalRecord i.val
  have sub : T ⊆ markedTerminal r := by
    rw [markedTerminal,←X.terminalRecord_covers]
    exact iUnion_subset fun i => subset_iUnion X.terminalRecord i.val
  have bad : T ⊆ (X.terminalPartition hr p).badEvent B := by
    intro ω h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨⟨i.val,?_⟩,hi⟩
    change (Fintype.card ↥i.val.2.1:ℝ)<B
    simpa only [Fintype.card_coe] using Nat.lt_ceil.mp i.property
  have raw := X.terminal_weighted_shortage hr p L w θ (Real.exp_pos (-κ)).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr kp)) ⌈B⌉₊ gap
  let en := markedEnergy p r L w
  have en0 : 0≤en := Real.sqrt_nonneg _
  have small : (∫ ω in T, markedPos L w ω ∂siteLaw p) ≤
      en*Real.sqrt ((siteLaw p).real ((X.terminalPartition hr p).badEvent B)) :=
    (actual_bad_cauchy sub (shapePoly_pos L w) (markedPos_memLp p L w)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (measureReal_mono bad)) en0)
  have shell := actual_bad_cauchy (Set.Subset.rfl (s:=markedTerminal r)) (shapePoly_pos L w) (markedPos_memLp p L w)
  have pow : (Real.exp (-κ))^(⌈B⌉₊-m) ≤ Real.exp (κ*(m:ℝ))*Real.exp (-(κ*B)) := by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : B ≤ ((⌈B⌉₊-m:ℕ):ℝ)+(m:ℝ) :=
      (Nat.le_ceil B).trans (by exact_mod_cast (show ⌈B⌉₊≤⌈B⌉₊-m+m by omega))
    nlinarith only [mul_le_mul_of_nonneg_left e kp]
  change ‖markedCF p r L w θ‖ ≤ _
  apply raw.trans
  refine (add_le_add small (mul_le_mul shell pow (pow_nonneg (Real.exp_pos _).le _)
    (mul_nonneg en0 (Real.sqrt_nonneg _)))).trans_eq ?_
  dsimp only [en,markedEnergy,markedPos]; ring
#print axioms terminal_marked_energy
end ReservoirExploration
end KiwiLean.R404.Triangular
end
