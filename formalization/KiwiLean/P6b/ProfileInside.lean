import KiwiLean.P6b.ProfileOffsets
import KiwiLean.P6b.ThresholdBox
import KiwiLean.P6b.DeletionDensity

/-! No asymptotic error at the integer phase: the rounded lattice
penalty is a lower bound for the actual number of internal edges. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion Finset
open scoped Classical
noncomputable section

variable {V I : Type}

def insideGraph (G : SimpleGraph V) (c : V → I) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

@[simp] theorem insideGraph_adj {G : SimpleGraph V} {c : V → I} {x y : V} :
    (insideGraph G c).Adj x y ↔ G.Adj x y ∧ c x = c y := Iff.rfl

variable [Fintype V] [Fintype I]

theorem same_pair_count (c : V → I) :
    (∑ i, (colorPart c i).card^2) =
      (univ.filter (fun z : V × V ↦ c z.2 = c z.1)).card := by
  calc
    _ = ∑ x, (colorPart c (c x)).card := by
      simpa only [colorPart,sum_const,smul_eq_mul,sq] using
        (sum_fiberwise' univ c (fun i ↦ (colorPart c i).card))
    _ = ∑ z : V × V, if c z.2 = c z.1 then (1:ℕ) else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [colorPart,sum_boole,Nat.cast_id]
    _ = _ := by rw [sum_boole,Nat.cast_id]

theorem internal_pair_count (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) :
    (∑ i, (colorPart c i).card^2) ≤
      (orderedMiss G).card + 2*(insideGraph G c).edgeFinset.card := by
  rw [same_pair_count,(insideGraph G c).two_mul_card_edgeFinset]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  rintro ⟨x,y⟩ h
  have he : c y = c x := (mem_filter.mp h).2
  by_cases ha : G.Adj x y
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ha,he.symm⟩)
  · exact mem_union_left _ ((mem_orderedMiss (G := G) (p := (x,y))).mpr ha)

theorem penalty_le_inside {t : ℕ} {p : ℝ} (ht : 1 ≤ t) (hI : Fintype.card I = t+1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) (i₀ : I)
    (hp : density G ≤ cap p (Fintype.card V)) :
    penalty t p (Fintype.card V) (colorPart c i₀).card ≤ (insideGraph G c).edgeFinset.card := by
  have hs : ∑ i, (colorPart c i).card = Fintype.card V := by
    simpa [colorPart] using sum_fiberwise univ c (fun _ ↦ (1:ℕ))
  have h := (balanced_min ht hI (fun i ↦ (colorPart c i).card) hs i₀).trans (internal_pair_count G c)
  have he : (collision t (Fintype.card V) (colorPart c i₀).card:ℝ) ≤
      ((orderedMiss G).card:ℝ) + 2*((insideGraph G c).edgeFinset.card:ℝ) := by exact_mod_cast h
  rw [penalty,cost_le_iff]
  rw [← density_scaled] at he
  linarith only [he,mul_le_mul_of_nonneg_left hp (sq_nonneg (Fintype.card V:ℝ))]

#print axioms internal_pair_count
#print axioms penalty_le_inside
end
end KiwiLean.P6b.Spread
