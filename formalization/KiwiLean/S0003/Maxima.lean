import KiwiLean.S0003.RareRates
import KiwiLean.S0003.Survey

/-! Extract a single vanishing error sequence from a uniform estimate
on separated tuples. The empty layer has error zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {α Ω ι β : Type*}

def maxima (s : Finset β) (f : β → ℝ) :=
  (insert (0:ℝ) (s.image f)).max' (Finset.insert_nonempty _ _)

lemma maxima_nonneg (s : Finset β) (f : β → ℝ) : 0 ≤ maxima s f :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

lemma maxima_le {s : Finset β} {f : β → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ s, f i ≤ a) : maxima s f ≤ a := by
  apply Finset.max'_le
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl|e
  · exact ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp e
  exact h i hi

lemma le_maxima {s : Finset β} (f : β → ℝ) {i : β} (hi : i ∈ s) :
    f i ≤ maxima s f :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hi))

theorem maxima_limit {l : Filter ι} {s : ι → Finset β} {f : ι → β → ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ j ∈ s i, f i j ≤ ε) :
    Tendsto (fun i => maxima (s i) (f i)) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (maxima_nonneg _ _)
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  filter_upwards [h a ha] with i hi
  exact (maxima_le ha.le hi).trans_lt hab

end KiwiLean.S0003
