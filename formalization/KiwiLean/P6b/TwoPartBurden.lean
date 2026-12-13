import KiwiLean.P6b.TwoPartSlice
import KiwiLean.P6b.TwoPartMaxima
import KiwiLean.P6b.DeletionDensity

/-! No asymptotic rounding or density slack is needed for the mixed
deficit. A core with two independent classes and no isolate-isolate
edges has to realize its true integer burden across the split. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Finset
open scoped Classical
noncomputable section

variable {V X A : Type} [Fintype V] [Fintype X] [Fintype A]

theorem density_edges (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ}
    (hd : density G ≤ cap p (Fintype.card V)) :
    (1-p)*((Fintype.card V).choose 2:ℝ) ≤ (G.edgeFinset.card:ℝ) := by
  by_cases hn : Fintype.card V = 0
  · rw [hn]
    simp
  have hn' : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast hn
  have h₁ : 2*G.edgeFinset.card + (orderedMiss G).card = (Fintype.card V)^2 := by
    rw [G.two_mul_card_edgeFinset]
    have H := card_filter_add_card_filter_not (s := (univ : Finset (V × V)))
      (fun z ↦ G.Adj z.1 z.2)
    rw [card_univ,Fintype.card_prod,← sq] at H
    exact H
  have h₂ : 2*(G.edgeFinset.card:ℝ) + ((orderedMiss G).card:ℝ) =
      (Fintype.card V:ℝ)^2 := by exact_mod_cast h₁
  have h₃ := mul_le_mul_of_nonneg_left hd (sq_nonneg (Fintype.card V:ℝ))
  rw [density_scaled,cap,mul_add,show (Fintype.card V:ℝ)^2*((1-p)/Fintype.card V) =
    (Fintype.card V:ℝ)*(1-p) by field_simp] at h₃
  rw [Nat.cast_choose_two]
  linarith only [h₂,h₃]

theorem pair_color_size (f : X → Bool) :
    (colorPart f false).card + (colorPart f true).card = Fintype.card X := by
  have H (I : Type) [Fintype I] (c : X → I) :
      ∑ i, (colorPart c i).card = Fintype.card X := by
    simpa [colorPart] using sum_fiberwise univ c (fun _ ↦ (1:ℕ))
  simpa only [Fintype.sum_bool,add_comm] using H Bool f

theorem mixed_capacity [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : X ⊕ A ≃ V) (f : X → Bool)
    (hc : ∀ x y, f x = f y → ¬G.Adj (baseMap e x) (baseMap e y))
    (ha : ∀ u v, ¬G.Adj (returned e u) (returned e v)) :
    G.edgeFinset.card ≤ (colorPart f false).card * (colorPart f true).card +
      (mixedEdges G e).card := by
  let C := (colorPart f false ×ˢ colorPart f true).image
    (fun z ↦ s(baseMap e z.1,baseMap e z.2))
  let M := (mixedEdges G e).image (fun z ↦ s(returned e z.1,baseMap e z.2))
  have hcol {x : X} {b : Bool} (h : f x = b) : x ∈ colorPart f b := by
    simp [colorPart,h]
  have hmix {u : A} {x : X} (h : G.Adj (returned e u) (baseMap e x)) :
      (u,x) ∈ mixedEdges G e := by simp [mixedEdges,h]
  have hsub : G.edgeFinset ⊆ C ∪ M := by
    intro z
    induction z using Sym2.ind with
    | h a b =>
      intro he
      have h := G.mem_edgeFinset.mp he
      obtain ⟨x|u,rfl⟩ := e.surjective a <;> obtain ⟨y|v,rfl⟩ := e.surjective b
      · have hxy : f x ≠ f y := fun h' ↦ hc x y h' h
        apply mem_union_left
        cases hx : f x <;> cases hy : f y
        · exact (hxy (hx.trans hy.symm)).elim
        · exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hcol hx,
            hcol hy⟩,rfl⟩
        · exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hcol hy,
            hcol hx⟩,Sym2.eq_swap⟩
        · exact (hxy (hx.trans hy.symm)).elim
      · exact mem_union_right _ (mem_image.mpr ⟨(v,x),hmix h.symm,
          Sym2.eq_swap⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(u,y),hmix h,rfl⟩)
      · exact (ha u v h).elim
  have hb : C.card ≤ (colorPart f false).card * (colorPart f true).card :=
    card_image_le.trans_eq (card_product _ _)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add hb card_image_le))

theorem mixed_burden [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : X ⊕ A ≃ V) (f : X → Bool) {p : ℝ}
    (hd : density G ≤ cap p (Fintype.card V))
    (hc : ∀ x y, f x = f y → ¬G.Adj (baseMap e x) (baseMap e y))
    (ha : ∀ u v, ¬G.Adj (returned e u) (returned e v)) :
    burden p (Fintype.card V) (Fintype.card A) (colorPart f true).card ≤
      (mixedEdges G e).card := by
  have hs := pair_color_size f
  have hsum := restored_card e
  rw [burden,edgeDeficit_le_iff,show Fintype.card V -
    (Fintype.card A + (colorPart f true).card) = (colorPart f false).card by omega]
  exact (density_edges G hd).trans (Nat.cast_le.mpr (mixed_capacity G e f hc ha))

#print axioms density_edges
#print axioms mixed_burden
end
end KiwiLean.P6b.TwoPart
