module
public import KiwiLean.P5a.Fresh
public import KiwiLean.P5a.GenerationLaw

/-! A sequential query can choose the next band from the answers so far.
Disjointness is required along the realized path only. The state can include
the complete transcript as well as the current profile. -/
@[expose] public section
namespace KiwiLean.P5a
open MeasureTheory ProbabilityTheory Real Finset

variable {ι τ : Type*} {size : ℕ → ℕ}

structure QueryPlan (ι τ : Type*) (size : ℕ → ℕ) where
  start : τ
  band : (i : ℕ) → τ → (Fin (size i) ↪ ι)
  update : (i : ℕ) → τ → (Fin (size i) → ℕ) → τ

namespace QueryPlan

variable (P : QueryPlan ι τ size)

def run : ℕ → (ι → ℕ) → τ
  | 0, _ => P.start
  | i+1, x => P.update i (run i x) (fun j => x (P.band i (run i x) j))

def cells (i : ℕ) (x : ι → ℕ) : Set ι := Set.range (P.band i (P.run i x))

def DisjointUpTo (n : ℕ) : Prop :=
  ∀ x i j, i < j → j < n → Disjoint (P.cells i x) (P.cells j x)

lemma run_congr (i : ℕ) {x y : ι → ℕ}
    (he : ∀ j < i, ∀ a ∈ P.cells j x, x a = y a) : P.run i y = P.run i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,run,ih (fun j hj => he j (by omega))]
    exact congrArg (P.update i (P.run i x)) (funext fun j =>
      (he i (by omega) _ ⟨j,rfl⟩).symm)

/-- This also applies to a fresh allocation after the queries are over. -/
theorem unread_of_disjoint {κ : Type*} (i : ℕ) (e : τ → (κ ↪ ι))
    (hd : ∀ x j, j < i → Disjoint (P.cells j x) (Set.range (e (P.run i x)))) :
    Unread (P.run i) e := by
  intro x y he
  apply P.run_congr
  exact fun j hj a ha => he a (Set.disjoint_left.mp (hd x j hj) ha)

theorem unread {n i : ℕ} (hd : P.DisjointUpTo n) (hi : i < n) :
    Unread (P.run i) (P.band i) :=
  P.unread_of_disjoint i _ fun x j hj => hd x j i hj hi

variable [MeasurableSpace τ] [Countable τ] [MeasurableSingletonClass τ]

theorem measurable_run (i : ℕ) : Measurable (P.run i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hm := measurable_selected (X := fun a (x : ι → ℕ) => x a) ih
      (fun a => measurable_pi_apply a) (P.band i)
    exact (measurable_of_countable (Function.uncurry (P.update i))).comp (ih.prodMk hm)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → ℕ} {n a i : ℕ}

noncomputable def reward (Z : ι → Ω → ℕ) (i : ℕ) (ω : Ω) : ℝ :=
  max (bandSum (size i) (selected Z (P.run i) (P.band i) ω)) 0

/-- Each new positive part has the same law as for a fixed band, and is
independent of the state that determined the band. -/
theorem reward_law (hd : P.DisjointUpTo n) (hi : i < n)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j k, μ.real {ω | Z j ω = k} = generationMass a k) :
    IndepFun (P.run i ∘ array Z) (P.reward Z i) μ ∧
    IdentDistrib (P.reward Z i)
      (fun ω => max (bandSum (size i) (fun j => Z (P.band i P.start j) ω)) 0) μ μ := by
  have hlaw (j k) : IdentDistrib (Z j) (Z k) μ μ := by
    refine ⟨(hm j).aemeasurable,(hm k).aemeasurable,Measure.ext_of_singleton fun v => ?_⟩
    rw [Measure.map_apply (hm j) (measurableSet_singleton _),
      Measure.map_apply (hm k) (measurableSet_singleton _)]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((hl j v).trans (hl k v).symm)
  obtain ⟨hind,hdist⟩ := (P.unread hd hi).fresh (P.measurable_run i) hm hz hlaw (P.band i P.start)
  have hf := measurable_of_countable (fun x => max (bandSum (size i) x) 0)
  exact ⟨hind.comp measurable_id hf,hdist.comp hf⟩

theorem reward_gain (hd : P.DisjointUpTo n) (hi : i < n)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j k, μ.real {ω | Z j ω = k} = generationMass a k)
    (ha : 1 ≤ a) (hs : a ≤ size i) :
    Integrable (P.reward Z i) μ ∧
    √((size i:ℝ)*a)/16 ≤ (∫ ω, P.reward Z i ω ∂μ) ∧
    (∫ ω, P.reward Z i ω ∂μ) ≤ √((size i:ℝ)*a) := by
  have he := (P.reward_law hd hi hz hm hl).2
  obtain ⟨hint,hlow,hup⟩ := generation_band_gain (fun j => Z (P.band i P.start j))
    (hz.precomp (P.band i P.start).injective) (fun _ => hm _) (fun _ => hl _) ha hs
  exact ⟨he.integrable_iff.mpr hint,hlow.trans_eq he.integral_eq.symm,he.integral_eq.le.trans hup⟩

theorem reward_second (hd : P.DisjointUpTo n) (hi : i < n)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j k, μ.real {ω | Z j ω = k} = generationMass a k) :
    Integrable (fun ω => (P.reward Z i ω)^2) μ ∧
    (∫ ω, (P.reward Z i ω)^2 ∂μ) ≤ 2*a*(size i:ℝ) := by
  have he := (P.reward_law hd hi hz hm hl).2.comp
    (show Measurable (fun x : ℝ => x^2) from measurable_id.pow_const _)
  obtain ⟨hint,hup⟩ := generation_band_gain_second (fun j => Z (P.band i P.start j))
    (hz.precomp (P.band i P.start).injective) (fun _ => hm _) (fun _ => hl _)
  exact ⟨he.integrable_iff.mpr hint,he.integral_eq.le.trans hup⟩

/-- Discarding rare failures preserves half the guaranteed gain even if
failure depends on the values returned by the queries. -/
lemma retained {Y : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hY : Integrable Y μ) (h₂ : Integrable (fun ω => (Y ω)^2) μ)
    (hg : s / 16 ≤ ∫ ω, Y ω ∂μ) (hv : (∫ ω, (Y ω)^2 ∂μ) ≤ 2*s^2)
    {G : Set Ω} (hG : MeasurableSet G) (hp : μ.real Gᶜ ≤ 1/2048) :
    s / 32 ≤ ∫ ω, G.indicator Y ω ∂μ := by
  have hh : ∀ ω, Y ω ≤ G.indicator Y ω +
      ((Y ω)^2 / (128*s) + 32*s*Gᶜ.indicator (1 : Ω → ℝ) ω) := by
    intro ω
    by_cases hw : ω ∈ G
    · rw [Set.indicator_of_mem hw, Set.indicator_of_notMem (show ω ∉ Gᶜ from not_not.mpr hw)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_mem (show ω ∈ Gᶜ from hw), zero_add,
        Pi.one_apply,mul_one]
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (Y ω - 64*s)]
  have h₀ : Integrable (Gᶜ.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator hG.compl
  have h₁ := hY.indicator hG
  have h₃ := h₂.div_const (128*s)
  have h₄ := h₀.const_mul (32*s)
  have h := integral_mono hY (h₁.add (h₃.add h₄)) hh
  have h' := integral_add h₁ (h₃.add h₄)
  simp only [Pi.add_apply] at h h'
  rw [h',integral_add h₃ h₄,integral_div,integral_const_mul,
    integral_indicator_one hG.compl] at h
  have hb : (∫ ω, (Y ω)^2 ∂μ) / (128*s) ≤ s/64 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith only [hg,h,hb,mul_le_mul_of_nonneg_left hp hs.le]

theorem retained_gain (hd : P.DisjointUpTo n)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j k, μ.real {ω | Z j ω = k} = generationMass a k)
    (ha : 1 ≤ a) (hs : ∀ i < n, a ≤ size i)
    {G : Set Ω} (hG : MeasurableSet G) (hp : μ.real Gᶜ ≤ 1/2048) :
    (∑ i ∈ range n, √((size i:ℝ)*a)/32) ≤
      ∫ ω, ∑ i ∈ range n, G.indicator (P.reward Z i) ω ∂μ := by
  have hg (i) (hi : i ∈ range n) := P.reward_gain hd (mem_range.mp hi) hz hm hl ha
    (hs i (mem_range.mp hi))
  rw [integral_finsetSum _ (fun i hi => (hg i hi).1.indicator hG)]
  refine sum_le_sum fun i hi => ?_
  have hv := P.reward_second hd (mem_range.mp hi) hz hm hl
  have hn : 0 < size i := ha.trans (hs i (mem_range.mp hi))
  apply retained (by positivity) (hg i hi).1 hv.1 (hg i hi).2.1 _ hG hp
  rw [sq_sqrt (by positivity)]
  exact hv.2.trans_eq (by ring)

end QueryPlan
end KiwiLean.P5a
