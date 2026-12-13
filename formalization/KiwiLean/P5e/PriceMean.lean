import KiwiLean.P5e.PriceClip
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A killed-price identity at any bounded stop, from local clipped
means and independent increments at deterministic times. The condition
on the restricted product law only concerns deterministic past events. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : E → ℝ} {M : Ω → ℝ}

theorem centered {A : Set Ω} (ha : MeasurableSet A)
    {Z Y : Ω → E} (hz : Measurable Z) (hy : Measurable Y)
    {G : Measure E} [IsProbabilityMeasure G] {δ : ℝ} (hf : Continuous f)
    (hi : Integrable M P) (hb : ∀ ω, ‖gain f δ (Z ω) (Y ω)‖ ≤ M ω)
    (hl : (P.restrict A).map (fun ω ↦ (Z ω,Y ω)) = ((P.restrict A).map Z).prod G)
    (hm : ∀ ω ∈ A, (∫ y, gain f δ (Z ω) y ∂G) = 0) :
    Integrable (A.indicator (fun ω ↦ gain f δ (Z ω) (Y ω))) P ∧
    (∫ ω, A.indicator (fun ω ↦ gain f δ (Z ω) (Y ω)) ω ∂P) = 0 := by
  let g := fun z : E × E ↦ gain f δ z.1 z.2
  have hg : Measurable g :=
    Measurable.ite (measurableSet_le measurable_snd.norm measurable_const)
      ((hf.measurable.comp (measurable_fst.add measurable_snd)).sub
        (hf.measurable.comp measurable_fst)) measurable_const
  have hzy := hz.prodMk hy
  have h' : Integrable (fun ω ↦ gain f δ (Z ω) (Y ω)) P :=
    hi.mono' (hg.comp hzy).aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨h'.indicator ha,?_⟩
  have hprod : Integrable g (((P.restrict A).map Z).prod G) := by
    rw [← hl]
    exact (integrable_map_measure hg.aestronglyMeasurable hzy.aemeasurable).mpr
      h'.integrableOn
  rw [integral_indicator ha]
  change (∫ ω, g (Z ω,Y ω) ∂P.restrict A) = 0
  rw [← integral_map hzy.aemeasurable hg.aestronglyMeasurable,hl,integral_prod g hprod,
    integral_map hz.aemeasurable hprod.integral_prod_left.aestronglyMeasurable]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem ha] with ω hw
  exact hm ω hw

variable {X : Ω → ℝ → E} {τ : Ω → ℝ} {δ : ℝ} {G : ℕ → Measure E}

def active (δ : ℝ) (τ : Ω → ℝ) (X : Ω → ℝ → E) (N i : ℕ) :=
  {ω | live δ (τ ω) (X ω) N i}

structure LocalMean (P : Measure Ω) (X : Ω → ℝ → E) (τ : Ω → ℝ)
    (f : E → ℝ) (δ : ℝ) (G : ℕ → Measure E) : Prop where
  meas : ∀ t, Measurable (fun ω ↦ X ω t)
  stop : ∀ ω, τ ω ∈ Icc (0:ℝ) 1
  past : ∀ N i, 0 < N → i < N → MeasurableSet (active δ τ X N i)
  fresh : ∀ N i, 0 < N → i < N →
    ((P.restrict (active δ τ X N i)).map
      (fun ω ↦ (X ω (tick N i),jump (X ω) N i))) =
        ((P.restrict (active δ τ X N i)).map (fun ω ↦ X ω (tick N i))).prod (G N)
  mean : ∀ N i, 0 < N → i < N → ∀ ω, tick N i < τ ω →
    (∫ y, gain f δ (X ω (tick N i)) y ∂G N) = 0

variable [∀ N, IsProbabilityMeasure (G N)]
    (h : LocalMean P X τ f δ G) (hf : Continuous f)
    (hi : Integrable M P) (hb : ∀ ω, ∀ t ∈ Icc (0:ℝ) 1, ‖f (X ω t)‖ ≤ M ω)
include h hf hi hb

theorem finite_mean {N : ℕ} (hn : 0 < N) :
    Integrable (fun ω ↦ pay f δ (τ ω) (X ω) N N) P ∧
    (∫ ω, pay f δ (τ ω) (X ω) N N ∂P) = ∫ ω, f (X ω 0) ∂P := by
  let d := fun i ↦ (active δ τ X N i).indicator
    (fun ω ↦ gain f δ (X ω (tick N i)) (jump (X ω) N i))
  have hd (i : ℕ) (h' : i < N) : Integrable (d i) P ∧ (∫ ω, d i ω ∂P) = 0 := by
    refine centered (h.past N i hn h') (h.meas _) ((h.meas _).sub (h.meas _))
      hf (hi.add hi) ?_ (h.fresh N i hn h') (fun ω hw ↦ h.mean N i hn h' ω hw.1)
    intro ω
    change ‖gain f δ (X ω (tick N i)) (jump (X ω) N i)‖ ≤ M ω + M ω
    have hu := hb ω _ (tick_mem hn h'.le)
    have hv := hb ω _ (tick_mem hn (Nat.succ_le_of_lt h'))
    unfold gain
    split
    · rw [jump,add_comm (X ω (tick N i)),sub_add_cancel]
      exact (norm_sub_le _ _).trans (add_le_add hv hu)
    · rw [norm_zero]
      exact add_nonneg ((norm_nonneg _).trans hu) ((norm_nonneg _).trans hu)
  have he : (fun ω ↦ pay f δ (τ ω) (X ω) N N) =
      fun ω ↦ f (X ω 0) + ∑ i ∈ Finset.range N, d i ω := rfl
  have hm : Integrable (fun ω ↦ f (X ω 0)) P :=
    hi.mono' (hf.measurable.comp (h.meas 0)).aestronglyMeasurable
      (ae_of_all _ (fun ω ↦ hb ω 0 ⟨le_rfl,zero_le_one⟩))
  have hu := fun i (h' : i ∈ Finset.range N) ↦ (hd i (Finset.mem_range.mp h')).1
  have hh := integrable_finsetSum (Finset.range N) hu
  rw [he]
  refine ⟨hm.add hh,?_⟩
  rw [integral_add hm hh,integral_finsetSum _ hu,
    Finset.sum_eq_zero (fun i h' ↦ (hd i (Finset.mem_range.mp h')).2),add_zero]

theorem stopped_mean (hx : ∀ ω, Continuous (X ω)) (hd : 0 < δ) :
    (∫ ω, f (X ω (τ ω)) ∂P) = ∫ ω, f (X ω 0) ∂P := by
  let F := fun (n : ℕ) ω ↦ pay f δ (τ ω) (X ω) (n+1) (n+1)
  have hh (n : ℕ) := finite_mean h hf hi hb (Nat.succ_pos n)
  have hu (n : ℕ) : ∀ᵐ ω ∂P, ‖F n ω‖ ≤ M ω := by
    refine ae_of_all _ (fun ω ↦ ?_)
    obtain ⟨j,hj,hz,_⟩ := trace f δ (X ω) (h.stop ω).1 (n+1) (n+1)
    unfold F
    rw [hz]
    exact hb ω _ (tick_mem (Nat.succ_pos n) hj)
  have hl := tendsto_integral_of_dominated_convergence (F := F)
    (f := fun ω ↦ f (X ω (τ ω))) M (fun n ↦ (hh n).1.aestronglyMeasurable) hi hu
    (ae_of_all _ fun ω ↦ pay_tendsto f δ (X ω) hf hd (hx ω) (h.stop ω))
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr (fun n ↦ (hh n).2.symm))

#print axioms stopped_mean
end
end KiwiLean.P5e.Cone.Mesh
