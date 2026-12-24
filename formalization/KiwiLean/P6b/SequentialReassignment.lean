import KiwiLean.P6b.Reassignment
import KiwiLean.P6b.BranchStability
import KiwiLean.P6b.Uniform

/-! P6b §3: a common partition, controlling all vertices and retaining
the original class limits, from the subsequential vertex criterion. -/
namespace KiwiLean.P6b
open Finset Filter KiwiLean.P6a Deletion
open scoped Topology
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
    {I : Type}

theorem radius_tendsto (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I)
    (hm : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (editRadius (G j) (c j):ℝ) / Fintype.card (V j)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun _ ↦ hb.trans_le (by positivity))
  · intro b hb
    filter_upwards [(tendsto_order.mp hm).2 ((b/2)^2) (by positivity)] with j hj
    have hn : 0 < (Fintype.card (V j):ℝ) := by positivity
    refine lt_of_le_of_lt ((div_le_iff₀ hn).mpr ?_) (half_lt_self hb)
    exact radius_le_of_mismatch (G j) (c j) (half_pos hb).le
      ((div_lt_iff₀ (pow_pos hn 2)).mp hj).le

private theorem rate_relabel_le {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) (c d : W → I) (D : ℕ)
    (h : mismatch G.Adj (fun x y ↦ d x ≠ d y) ≤ mismatch G.Adj (fun x y ↦ c x ≠ c y) +
      2 * D * Fintype.card W) :
    editRate G d ≤ editRate G c + 2 * ((D:ℝ) / Fintype.card W) := by
  have hc : (mismatch G.Adj (fun x y ↦ d x ≠ d y):ℝ) ≤
      (mismatch G.Adj (fun x y ↦ c x ≠ c y):ℝ) + 2 * D * Fintype.card W := by
    exact_mod_cast h
  unfold editRate
  refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (Fintype.card W:ℝ)^2)).trans_eq ?_
  have hn : 0 < (Fintype.card W:ℝ) := by positivity
  rw [add_div]
  congr 1
  field_simp

/-- Each vertex sequence on each subsequence admits a further subsequence
with few neighbors in one fixed class and few nonneighbors outside it. -/
def SparseAssignments (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) : Prop :=
  Uniform.SparseChoices (V := V) (I := I)
    (fun j u i ↦ (neighborsFor (G j) (c j) u i).card)
    (fun j u i ↦ (outsideMiss (G j) (c j) u i).card)
    (fun j ↦ Fintype.card (V j))

private theorem relabel_neighbors_le {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (c d : W → I) (u : W) :
    (neighborsFor G d u (d u)).card ≤ (neighborsFor G c u (d u)).card + (moved c d).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  obtain ⟨he,hg⟩ := mem_neighborsFor.mp hy
  by_cases hh : c y = d y
  · exact mem_union_left _ (mem_neighborsFor.mpr ⟨hh.trans he,hg⟩)
  · exact mem_union_right _ (mem_moved.mpr hh)

theorem reassign_graphs_both [∀ j, DecidableEq (V j)] [Fintype I] [Nonempty I]
    (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) (v : I → ℝ)
    (hv : ∀ i, 0 < v i)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i)))
    (hm : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0))
    (hs : SparseAssignments G c) :
    ∃ (d : ∀ j, V j → I) (Δ : ℕ → ℕ),
      (∀ i, Tendsto (fun j ↦ partMass (d j) i) atTop (𝓝 (v i))) ∧
      Tendsto (fun j ↦ editRate (G j) (d j)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (Δ j:ℝ) / Fintype.card (V j)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ u, (crossMiss (G j) (d j) u).card ≤ Δ j ∧
        (neighborsFor (G j) (d j) u (d j u)).card ≤ Δ j := by
  unfold SparseAssignments at hs
  obtain ⟨d,K,hK,hD⟩ := Uniform.reassign hs
  have hd := radius_tendsto G c hm
  let Δ (j : ℕ) := K j + editRadius (G j) (c j)
  have hΔ : Tendsto (fun j ↦ (Δ j:ℝ) / Fintype.card (V j)) atTop (𝓝 0) := by
    simpa only [Δ,Nat.cast_add,add_div,add_zero] using hK.add hd
  have hw : ∀ᶠ j in atTop, ∀ i, Δ j < (colorPart (c j) i).card := by
    refine eventually_all.mpr ?_
    intro i
    filter_upwards [hΔ.eventually_lt (hp i) (hv i)] with j hj
    have hn : 0 < (Fintype.card (V j):ℝ) := by positivity
    change (Δ j:ℝ) / Fintype.card (V j) < ((colorPart (c j) i).card:ℝ) / Fintype.card (V j) at hj
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hn).mp hj)
  have hb := hw.mono (fun j hj ↦ reassign_bounds (G j) (c j) (d j) (K j)
    (fun u ↦ (hD j u).1) hj)
  refine ⟨d,Δ,?_,?_,hΔ,?_⟩
  · intro i
    have hl := (hp i).sub hd
    have hu := (hp i).add hd
    rw [sub_zero] at hl
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hb] with j hj
      linarith only [(abs_le.mp (hj.2.1 i)).2]
    · filter_upwards [hb] with j hj
      linarith only [(abs_le.mp (hj.2.1 i)).1]
  · have hu := hm.add (hd.const_mul (2:ℝ))
    rw [mul_zero,add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall (fun _ ↦ editRate_nonneg _ _)) ?_
    filter_upwards [hb] with j hj
    exact rate_relabel_le _ _ _ _ hj.2.2.2

  · filter_upwards [hb] with j hj
    intro u
    exact ⟨hj.2.2.1 u,(relabel_neighbors_le (G j) (c j) (d j) u).trans
      (Nat.add_le_add ((Nat.le_add_right _ _).trans (hD j u).1) hj.1)⟩

theorem reassign_graphs [∀ j, DecidableEq (V j)] [Fintype I] [Nonempty I]
    (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) (v : I → ℝ)
    (hv : ∀ i, 0 < v i)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i)))
    (hm : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0))
    (hs : SparseAssignments G c) :
    ∃ (d : ∀ j, V j → I) (Δ : ℕ → ℕ),
      (∀ i, Tendsto (fun j ↦ partMass (d j) i) atTop (𝓝 (v i))) ∧
      Tendsto (fun j ↦ editRate (G j) (d j)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (Δ j:ℝ) / Fintype.card (V j)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ u, (crossMiss (G j) (d j) u).card ≤ Δ j := by
  obtain ⟨d,Δ,hd,he,hΔ,hw⟩ := reassign_graphs_both G c v hv hp hm hs
  exact ⟨d,Δ,hd,he,hΔ,hw.mono (fun _ h u ↦ (h u).1)⟩

#print axioms reassign_graphs_both
#print axioms radius_tendsto
#print axioms reassign_graphs
end
end KiwiLean.P6b
