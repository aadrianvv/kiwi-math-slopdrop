import KiwiLean.P6b.ProbeBad

/-! Move the good vertices into their chosen classes. Bad vertices
retain their old labels. Only o(n) labels move; both kinds of per-vertex
error are then controlled at every good vertex. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter
open scoped Classical Topology
noncomputable section

section Finite

variable {V I : Type} [Fintype V]

def ProbeGood (G : SimpleGraph V) (c : V → I) (δ : ℝ) (u : V) : Prop :=
  ((crossMiss G c u).card:ℝ) ≤ δ*Fintype.card V ∧ neighborMass G c u (c u) ≤ δ

private theorem type_assignment (G : SimpleGraph V) (c : V → I) (δ : ℝ) (u : V) :
    ∃ i : I, (u ∈ badVertices G c δ → i = c u) ∧
      (u ∉ badVertices G c δ → typeDistance G c u i ≤ δ) := by
  by_cases hu : u ∈ badVertices G c δ
  · exact ⟨c u,fun _ ↦ rfl,fun hn ↦ (hn hu).elim⟩
  have hh : ¬∀ i, δ < typeDistance G c u i := fun h ↦ hu (mem_filter.mpr ⟨mem_univ _,h⟩)
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,fun h ↦ (hu h).elim,fun _ ↦ hi⟩

private theorem moved_bound (G : SimpleGraph V) (c d : V → I)
    (hsmall : ∀ u, c u ≠ d u → (neighborsFor G c u (d u)).card + editRadius G c <
      (colorPart c (d u)).card) :
    (moved c d).card ≤ editRadius G c := by
  refine le_trans (card_le_card ?_) (trim_crossBad G c)
  intro u hu
  have hs : colorPart c (d u) ⊆ neighborsFor G c u (d u) ∪ crossMiss G c u := by
    intro y hy
    have he : c y = d u := (mem_filter.mp hy).2
    by_cases h : G.Adj u y
    · exact mem_union_left _ (mem_neighborsFor.mpr ⟨he,h⟩)
    · exact mem_union_right _ (mem_crossMiss.mpr ⟨(by rw [he]; exact mem_moved.mp hu),h⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  exact mem_crossBad.mpr
    (Nat.lt_of_add_lt_add_left ((hsmall u (mem_moved.mp hu)).trans_le hc))

private theorem neighbors_le (G : SimpleGraph V) (c d : V → I) (u : V) :
    (neighborsFor G d u (d u)).card ≤ (neighborsFor G c u (d u)).card + (moved c d).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  obtain ⟨he,hg⟩ := mem_neighborsFor.mp hy
  by_cases hh : c y = d y
  · exact mem_union_left _ (mem_neighborsFor.mpr ⟨hh.trans he,hg⟩)
  · exact mem_union_right _ (mem_moved.mpr hh)

private theorem edit_bound [Nonempty V] (G : SimpleGraph V) (c d : V → I) :
    editRate G d ≤ editRate G c + 2 * (((moved c d).card:ℝ) / Fintype.card V) := by
  have hc : (mismatch G.Adj (fun x y ↦ d x ≠ d y):ℝ) ≤
      (mismatch G.Adj (fun x y ↦ c x ≠ c y):ℝ) + 2 * (moved c d).card * Fintype.card V := by
    exact_mod_cast relabel_mismatch G c d
  unfold editRate
  refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (Fintype.card V:ℝ)^2)).trans_eq ?_
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  rw [add_div]
  congr 1
  field_simp

private theorem small_after_move [Nonempty V] (G : SimpleGraph V) (c d : V → I)
    (u : V) {δ : ℝ} (hd : typeDistance G c u (d u) ≤ δ)
    (hm : ((moved c d).card:ℝ)/Fintype.card V ≤ δ) :
    ProbeGood G d (2*δ) u := by
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  have h₁ : ((crossMiss G d u).card:ℝ) ≤
      ((outsideMiss G c u (d u)).card:ℝ)+(moved c d).card := by
    exact_mod_cast relabel_crossMiss G c d u
  have h₂ : ((neighborsFor G d u (d u)).card:ℝ) ≤
      ((neighborsFor G c u (d u)).card:ℝ)+(moved c d).card := by
    exact_mod_cast neighbors_le G c d u
  unfold typeDistance neighborMass at hd
  rw [← add_div,div_le_iff₀ hn] at hd
  rw [div_le_iff₀ hn] at hm
  constructor
  · linarith only [hm,hd,h₁,Nat.cast_nonneg (α := ℝ) (neighborsFor G c u (d u)).card]
  · unfold neighborMass
    rw [div_le_iff₀ hn]
    linarith only [hm,hd,h₂,Nat.cast_nonneg (α := ℝ) (outsideMiss G c u (d u)).card]

end Finite

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
    {I : Type} [Fintype I] {δ : ℝ}

theorem relabel_small (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) (v : I → ℝ)
    (hδ : 0 < δ) (hv : ∀ i, 2*δ < v i)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i)))
    (he : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0)) :
    ∃ d : ∀ j, V j → I, (∀ i, Tendsto (fun j ↦ partMass (d j) i) atTop (𝓝 (v i))) ∧
      Tendsto (fun j ↦ editRate (G j) (d j)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ u ∉ badVertices (G j) (c j) δ, ProbeGood (G j) (d j) (2*δ) u := by
  choose d hd using fun j u ↦ type_assignment (G j) (c j) δ u
  have hr := radius_tendsto G c he
  have hw : ∀ᶠ j in atTop, ∀ i, 2*δ < partMass (c j) i :=
    eventually_all.mpr fun i ↦ (hp i).eventually_const_lt (hv i)
  have hm : ∀ᶠ j in atTop, (moved (c j) (d j)).card ≤ editRadius (G j) (c j) := by
    filter_upwards [hw,hr.eventually_lt_const hδ] with j hj hj'
    apply moved_bound
    intro u hu
    have hh := (hd j u).2 (fun h ↦ hu ((hd j u).1 h).symm)
    have h₁ : neighborMass (G j) (c j) u (d j u) ≤ δ := by
      unfold typeDistance at hh
      exact le_trans (le_add_of_nonneg_right (by positivity)) hh
    have h₂ := (add_lt_add_of_le_of_lt h₁ hj').trans
      ((show δ+δ = 2*δ by ring).trans_lt (hj (d j u)))
    unfold neighborMass partMass at h₂
    rw [← add_div] at h₂
    have hn : 0 < (Fintype.card (V j):ℝ) := by positivity
    exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp h₂
  have hf : Tendsto (fun j ↦ ((moved (c j) (d j)).card:ℝ) / Fintype.card (V j))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    exact hm.mono (fun _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))
  refine ⟨d,?_,?_,?_⟩
  · intro i
    have hl := (hp i).sub hf
    have hu := (hp i).add hf
    rw [sub_zero] at hl
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · exact Eventually.of_forall fun j ↦ by
        linarith only [(abs_le.mp (relabel_partMass (c j) (d j) i)).2]
    · exact Eventually.of_forall fun j ↦ by
        linarith only [(abs_le.mp (relabel_partMass (c j) (d j) i)).1]
  · have hh := he.add (hf.const_mul (2:ℝ))
    rw [mul_zero,add_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ ↦ editRate_nonneg _ _) (Eventually.of_forall fun _ ↦ edit_bound _ _ _)
  · filter_upwards [hf.eventually_lt_const hδ] with j hj
    exact fun u hu ↦ small_after_move _ _ _ _ ((hd j u).2 hu) hj.le

#print axioms relabel_small
end
end KiwiLean.P6b.Spread
