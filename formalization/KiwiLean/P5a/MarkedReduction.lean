import KiwiLean.P5a.FirstMark

/-! Taking observations immediately after each good mark. The marks
and increments in a given time slot need not be independent. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

variable {A : Type*} [MeasurableSpace A] {μ : Measure (ℕ → A)}
  {G : Set A} {g : A → ℝ}

def increments (g : A → ℝ) (i : ℕ) (ω : ℕ → A) : ℝ := g (ω i)

def pay (g : A → ℝ) (G : Set A) (ω : ℕ → A) : ℝ :=
  walk (sample (increments g) ω) (first G ω)

def markedSums (g : A → ℝ) (G : Set A) :=
  rewards (restart (first G)) (pay g G)

theorem PathLaw.increments_iid (h : PathLaw μ) (hm : Measurable g) :
    IID (increments g) μ :=
  ⟨fun i ↦ hm.comp (measurable_pi_apply i),h.indep.comp (fun _ ↦ g) (fun _ ↦ hm),
    fun i j ↦ (h.law i j).comp hm⟩

theorem measurable_pay (hm : Measurable g) (hg : MeasurableSet G) :
    Measurable (pay g G) := by
  have H : Measurable (fun z : (ℕ → A) × ℕ ↦ walk (sample (increments g) z.1) z.2) :=
    measurable_from_prod_countable_left (fun k ↦ (measurable_walk k).comp
      (Measurable.of_eval (fun i ↦ hm.comp (measurable_pi_apply i))))
  exact H.comp (measurable_id.prodMk (measurable_first hg))

omit [MeasurableSpace A] in
theorem first_pay_prefix (g : A → ℝ) (G : Set A) (k : ℕ) (x y : ℕ → A)
    (ht : first G x = k+1) (he : ∀ i < k+1, x i = y i) :
    first G y = k+1 ∧ pay g G x = pay g G y := by
  obtain ⟨hf,hk⟩ := first_iff.mp ht
  have ht' : first G y = k+1 := by
    refine first_iff.mpr ⟨mem_misses.mpr (fun i hi ↦ ?_),?_⟩
    · rw [← he i (by omega)]
      exact mem_misses.mp hf i hi
    · rwa [← he k (by omega)]
  refine ⟨ht',?_⟩
  rw [pay,pay,ht,ht']
  unfold walk
  exact sum_congr rfl (fun i hi ↦ congrArg g (he i (mem_range.mp hi)))

variable [Nonempty A] [IsProbabilityMeasure μ]

theorem PathLaw.marked_iid (h : PathLaw μ) (hm : Measurable g) (hg : MeasurableSet G)
    (hq : missProb μ G < 1) : IID (markedSums g G) μ := by
  obtain ⟨hR,hi⟩ := h.restart_fresh (measurable_first hg) (h.first_pos hg hq)
    (measurable_pay hm hg) (first_pay_prefix g G)
  exact iid hR (measurable_pay hm hg) hi

/-- The order-sharp lower bound on marked block sums transfers to the
original walk. This includes deleting zero increments. -/
theorem PathLaw.lower_of_marks (h : PathLaw μ) (hm : Measurable g) (hg : MeasurableSet G)
    (hq : missProb μ G < 1) {F : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ n in atTop, c * F n ≤ meanLis (markedSums g G) μ n) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b * F n ≤ meanLis (increments g) μ n := by
  obtain ⟨hR,hi⟩ := h.restart_fresh (measurable_first hg) (h.first_pos hg hq)
    (measurable_pay hm hg) (first_pay_prefix g G)
  refine lower (h.increments_iid hm) hR (measurable_pay hm hg) hi
    (measurable_first hg) (h.first_mean hg hq).1 ?_ hc hl
  filter_upwards [h.first_pos hg hq] with ω hw
  exact ⟨hw,rfl,rfl⟩

#print axioms PathLaw.lower_of_marks
#print axioms PathLaw.marked_iid
end
end KiwiLean.P5a.Renewal
