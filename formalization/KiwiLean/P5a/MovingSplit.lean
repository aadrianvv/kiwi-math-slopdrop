module

public import KiwiLean.P5a.ClockSeparation
public import KiwiLean.P5a.MovingLevels

/-! # From ordered subinterval comparisons to summed split errors

Choose the worst subinterval of each node *before* applying the uniform
comparison inequality. The two child discrepancies are paid for by the
next level. Every child is charged exactly once. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset MeasureTheory Real

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {n m d : ℕ} {r : ℤ} {A A' : ℝ}

private theorem worst_interval {l u : ℕ} (h : l ≤ u) (g : ℕ → ℝ) :
    ∃ i j, l ≤ i ∧ i ≤ j ∧ j ≤ u ∧ ∀ x y, Ico x y ⊆ Ico l u →
      |∑ t ∈ Ico x y, g t| ≤ |∑ t ∈ Ico i j, g t| := by
  let T := ((Icc l u) ×ˢ (Icc l u)).filter fun p => p.1 ≤ p.2
  have ht : T.Nonempty := ⟨(l,l), by simp [T,h]⟩
  obtain ⟨⟨i,j⟩,hp,hmax⟩ := exists_max_image T
    (fun p => |∑ t ∈ Ico p.1 p.2, g t|) ht
  simp only [T, mem_filter, mem_product, mem_Icc] at hp
  refine ⟨i,j,hp.1.1.1,hp.2,hp.1.2.2,?_⟩
  intro x y hxy
  rcases le_or_gt y x with h₀ | h₀
  · rw [Ico_eq_empty_of_le h₀, sum_empty, abs_zero]
    exact abs_nonneg _
  have hx := mem_Ico.mp (hxy (mem_Ico.mpr ⟨le_rfl,h₀⟩))
  have hy := mem_Ico.mp (hxy (show y-1 ∈ Ico x y from mem_Ico.mpr ⟨by omega,by omega⟩))
  exact hmax (x,y) (by simp only [T,mem_filter,mem_product,mem_Icc]; omega)

/-- A summed budget for the worst interval at every nonroot node of
one level. This quantifies over arbitrary schedules, not only maximizers. -/
def LevelErrors (K : ℝ → ℝ) (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (d m : ℕ) (A : ℝ) : Prop :=
  ∀ z : ℕ → ℤ, Monotone z → ∃ e : ClockNode (m+1) → ℝ, (∑ p, e p) ≤ A ∧
    ∀ p, 0 ≤ e p ∧ ∀ i j, Ico i j ⊆ times z n (block r d p) →
      |(∑ t ∈ Ico i j, nodeClock K S r d p t) -
        (∑ t ∈ Ico i j, parentClock K S r d p t)| ≤ e p

/-- Select the subintervals maximizing the errors after seeing the path. -/
theorem levelErrors_of_ordered {f : ℕ → ClockNode (m+1)}
    (ho : ∀ i j, i < j → j < 2^(m+1) →
      left r d (f i) + width d (m+1) ≤ left r d (f j))
    (hs : ∀ g : ClockNode (m+1) → ℝ, (∑ i ∈ range (2^(m+1)), g (f i)) = ∑ p, g p)
    (h : ∀ a b : ℕ → ℕ, (∀ i < 2^(m+1), a i ≤ b i ∧ b i ≤ n) →
      (∀ i j, i < j → j < 2^(m+1) → b i ≤ a j) →
      (∑ i ∈ range (2^(m+1)), |∑ t ∈ Ico (a i) (b i),
        (nodeClock K S r d (f i) t - parentClock K S r d (f i) t)|) ≤ A) :
    LevelErrors K S n r d m A := by
  intro z hz
  let G := fun (p : ClockNode (m+1)) t => nodeClock K S r d p t - parentClock K S r d p t
  choose a b ha hab hb hmax using fun p : ClockNode (m+1) =>
    worst_interval (startTime_le_endTime z n r d p) (G p)
  let e := fun p => |∑ t ∈ Ico (a p) (b p), G p t|
  refine ⟨e,?_,fun p => ⟨abs_nonneg _,?_⟩⟩
  · rw [← hs e]
    exact h (fun i => a (f i)) (fun i => b (f i))
      (fun i _ => ⟨hab _, (hb (f i)).trans (edgeTime_le _ _ _)⟩)
      (fun i j hij hj => (hb (f i)).trans ((edgeTime_mono z n (ho i j hij hj)).trans (ha (f j))))
  · intro i j hij
    rw [← sum_sub_distrib]
    apply hmax p i j
    rwa [times_edges hz] at hij

theorem LevelErrors.split (h : LevelErrors K S n r d m A)
    (h' : LevelErrors K S n r d (m+1) A') {z : ℕ → ℤ} (hz : Monotone z) :
    ∃ e : ClockNode (m+1) → ℝ, (∑ p, e p) ≤ A + A' ∧
      ∀ p, SplitErrors K S z n r d p (e p) := by
  obtain ⟨f,hf,hp⟩ := h z hz
  obtain ⟨g,hg,hq⟩ := h' z hz
  let e := fun p => f p + (g (clockChild p true) + g (clockChild p false))
  refine ⟨e,?_,?_⟩
  · let E : Bool × ClockNode (m+1) ≃ ClockNode (m+2) := Fin.consEquiv (fun _ => Bool)
    rw [← Fintype.sum_equiv E (fun i => g (E i)) g (fun _ => rfl),
      Fintype.sum_prod_type_right] at hg
    simp only [Fintype.sum_bool] at hg
    unfold e
    rw [sum_add_distrib]
    exact add_le_add hf hg
  intro p
  have hp₀ := (hp p).1
  have hl := (hq (clockChild p false)).1
  have hr := (hq (clockChild p true)).1
  constructor
  · exact fun i j hij => ((hp p).2 i j hij).trans (le_add_of_nonneg_right (add_nonneg hr hl))
  intro b
  have hh := (hq (clockChild p b)).2 _ _ (times_edges hz n r d (clockChild p b)).symm.subset
  rw [← times_edges hz n r d (clockChild p b)] at hh
  simp only [parentClock, clockParent_child] at hh
  exact hh.trans (by unfold e; cases b <;> linarith only [hp₀,hl,hr])

end KiwiLean.P5a.ClockGrid
