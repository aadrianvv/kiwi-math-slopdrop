import KiwiLean.P6b.ProfileInside
import KiwiLean.P6b.NondegreeParts

/-! Exact internal and missing counts for an arbitrary partition.
All graph densities use ordered pairs with replacement; H,D count
ordinary unordered edges. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Extremes KiwiLean.P6b.Spread KiwiLean.P6b.Deletion Finset
open scoped Classical
noncomputable section

variable {V I : Type}

def missedGraph (G : SimpleGraph V) (c : V → I) : SimpleGraph V where
  Adj x y := c x ≠ c y ∧ ¬G.Adj x y
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1,fun hy ↦ h.2 hy.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem missedGraph_adj {G : SimpleGraph V} {c : V → I} {x y : V} :
    (missedGraph G c).Adj x y ↔ c x ≠ c y ∧ ¬G.Adj x y := Iff.rfl

variable [Fintype V]

def internalCount (G : SimpleGraph V) (c : V → I) := (insideGraph G c).edgeFinset.card
def missingCount (G : SimpleGraph V) (c : V → I) := (missedGraph G c).edgeFinset.card

theorem internal_zero (G : SimpleGraph V) (c : V → I) :
    internalCount G c = 0 ↔ ∀ x y, G.Adj x y → c x ≠ c y := by
  constructor
  · intro h x y hxy he
    have hh : s(x,y) ∈ (insideGraph G c).edgeFinset := SimpleGraph.mem_edgeFinset.mpr ⟨hxy,he⟩
    exact (card_pos.mpr ⟨_,hh⟩).ne' h
  · intro h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have hh := (insideGraph G c).mem_edgeFinset.mp he
      exact h x y hh.1 hh.2

theorem missing_zero (G : SimpleGraph V) (c : V → I) :
    missingCount G c = 0 ↔ ∀ x y, c x ≠ c y → G.Adj x y := by
  constructor
  · intro h x y hxy
    by_contra he
    have hh : s(x,y) ∈ (missedGraph G c).edgeFinset := SimpleGraph.mem_edgeFinset.mpr ⟨hxy,he⟩
    exact (card_pos.mpr ⟨_,hh⟩).ne' h
  · intro h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have hh := (missedGraph G c).mem_edgeFinset.mp he
      exact hh.2 (h x y hh.1)

variable [Fintype I]

theorem defect_count (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) :
    (orderedMiss G).card + 2*internalCount G c =
      (∑ i, (colorPart c i).card^2) + 2*missingCount G c := by
  rw [same_pair_count,internalCount,missingCount,(insideGraph G c).two_mul_card_edgeFinset,
    (missedGraph G c).two_mul_card_edgeFinset]
  simp only [orderedMiss,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases ha : G.Adj z.1 z.2 <;> by_cases he : c z.1 = c z.2 <;>
    simp [ha,he,eq_comm]

theorem defect_density (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) :
    (Fintype.card V:ℝ)^2 * density G + 2*internalCount G c =
      (∑ i, ((colorPart c i).card:ℝ)^2) + 2*missingCount G c := by
  rw [density_scaled]
  exact_mod_cast defect_count G c

theorem penalty_le_defect {t : ℕ} {p : ℝ} (ht : 1 ≤ t) (hI : Fintype.card I = t+1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) (i₀ : I)
    (hp : density G ≤ cap p (Fintype.card V)) :
    penalty t p (Fintype.card V) (colorPart c i₀).card ≤ internalCount G c - missingCount G c := by
  have hs : ∑ i, (colorPart c i).card = Fintype.card V := by
    simpa [colorPart] using sum_fiberwise univ c (fun _ ↦ (1:ℕ))
  have hh := balanced_min ht hI (fun i ↦ (colorPart c i).card) hs i₀
  have he := defect_count G c
  have h₁ : collision t (Fintype.card V) (colorPart c i₀).card ≤
      (orderedMiss G).card + 2*(internalCount G c - missingCount G c) := by omega
  have h₂ : (collision t (Fintype.card V) (colorPart c i₀).card:ℝ) ≤
      ((orderedMiss G).card:ℝ) + 2*((internalCount G c - missingCount G c:ℕ):ℝ) := by
    exact_mod_cast h₁
  rw [penalty,cost_le_iff]
  rw [← density_scaled] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left hp (sq_nonneg (Fintype.card V:ℝ))]

#print axioms defect_count
#print axioms defect_density
#print axioms penalty_le_defect
end
end KiwiLean.P6b.Exact
