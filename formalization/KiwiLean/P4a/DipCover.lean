import KiwiLean.P4a.DominatedLaw

/-! Compact sample paths with negative endpoint values are covered by
countably many translates of the survival event. A matching law on the
given observation times suffices; no uncountable joint modification is used. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
noncomputable section

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ι → ℝ} {g f : ℝ → ℝ} {q : ι → ℝ} {t : ℝ}

def survive (X : Ω → ι → ℝ) : Set Ω := {ω | ∀ i, X ω i ≤ 0}

theorem measurable_survive [Countable ι] (hX : Measurable X) :
    MeasurableSet (survive X) := by
  simp only [survive,ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le ((measurable_pi_apply i).comp hX) measurable_const

/-- It suffices that every measurable event containing the samples of
every continuous path has full probability. -/
def WindowRegular (P : Measure Ω) (q : ι → ℝ) (X : Ω → ι → ℝ) : Prop :=
  ∀ A : Set (ι → ℝ), MeasurableSet A → (∀ f : ℝ → ℝ, Continuous f → f ∘ q ∈ A) →
    ∀ᵐ ω ∂P, X ω ∈ A

theorem regular_of_law {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Y : Ω' → ℝ → ℝ} (hX : Measurable X)
    (hY : AEMeasurable (fun ω ↦ Y ω ∘ q) P') (hc : ∀ᵐ ω ∂P', Continuous (Y ω))
    (hl : P.map X = P'.map (fun ω ↦ Y ω ∘ q)) : WindowRegular P q X := by
  intro A hA he
  apply (ae_map_iff (μ := P) hX.aemeasurable hA).mp
  rw [hl]
  apply (ae_map_iff hY hA).mpr
  exact hc.mono fun ω hω ↦ he _ hω

structure Dip (t : ℝ) (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  start : g 0 = 0
  finish : g t = 0
  nonpos : ∀ x, g x ≤ 0
  neg : ∀ x ∈ Ioo 0 t, g x < 0

theorem Dip.push (hg : Dip t g) (hf : Continuous f) (h₀ : f 0 < 0) (h₁ : f t < 0) :
    ∃ n : ℕ, ∀ x ∈ Icc 0 t, f x + (n:ℝ) * g x < 0 := by
  let U := fun n : ℕ ↦ {x | f x + (n:ℝ) * g x < 0}
  have ho : ∀ n, IsOpen (U n) := fun n ↦
    isOpen_lt (hf.add (hg.cont.const_mul n)) continuous_const
  have hc : Icc 0 t ⊆ ⋃ n, U n := by
    intro x hx
    apply mem_iUnion.mpr
    rcases hx.1.eq_or_lt with rfl|hx₀
    · exact ⟨0,by simpa [U] using h₀⟩
    rcases hx.2.eq_or_lt with rfl|hx₁
    · exact ⟨0,by simpa [U] using h₁⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (f x / (-g x))
    rw [div_lt_iff₀ (neg_pos.mpr (hg.neg x ⟨hx₀,hx₁⟩)),mul_neg] at hn
    exact ⟨n,lt_neg_iff_add_neg.mp hn⟩
  have hm : Monotone U := by
    intro m n hmn x hx
    exact lt_of_le_of_lt (add_le_add_right
      (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hmn) (hg.nonpos x)) (f x)) hx
  exact isCompact_Icc.elim_directed_cover U ho hc hm.directed_le

theorem Dip.cover [Countable ι] (hg : Dip t g) (hr : WindowRegular P q X)
    (hq : ∀ i, q i ∈ Icc 0 t) {i j : ι} (hi : q i = 0) (hj : q j = t) :
    ∀ᵐ ω ∂P, X ω i < 0 → X ω j < 0 →
      ∃ n : ℕ, ∀ k, X ω k + (n:ℝ) * g (q k) ≤ 0 := by
  let A (n : ℕ) := {y : ι → ℝ | ∀ k, y k + (n:ℝ) * g (q k) ≤ 0}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurable_survive (X := fun (y : ι → ℝ) k ↦ y k + (n:ℝ) * g (q k))
      (Measurable.of_eval fun k ↦ (measurable_pi_apply k).add_const _)
  let B := {y : ι → ℝ | 0 ≤ y i} ∪ {y | 0 ≤ y j} ∪ ⋃ n, A n
  have hB : MeasurableSet B :=
    ((measurableSet_le measurable_const (measurable_pi_apply i)).union
      (measurableSet_le measurable_const (measurable_pi_apply j))).union (MeasurableSet.iUnion hA)
  have he (f : ℝ → ℝ) (hf : Continuous f) : f ∘ q ∈ B := by
    by_cases h₀ : 0 ≤ f 0
    · exact Or.inl (Or.inl (by simpa [hi] using h₀))
    by_cases h₁ : 0 ≤ f t
    · exact Or.inl (Or.inr (by simpa [hj] using h₁))
    obtain ⟨n,hn⟩ := hg.push hf (lt_of_not_ge h₀) (lt_of_not_ge h₁)
    exact Or.inr (mem_iUnion.mpr ⟨n,fun k ↦ (hn _ (hq k)).le⟩)
  filter_upwards [hr B hB he] with ω hω h₀ h₁
  exact mem_iUnion.mp (hω.resolve_left (fun h ↦ h.elim h₀.not_ge h₁.not_ge))

#print axioms regular_of_law
#print axioms Dip.cover
end
end KiwiLean.P4a
