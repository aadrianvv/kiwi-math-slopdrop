import KiwiLean.R404.HexLayer

/-! # Four distinct inward paths through the hexagonal rings

To shorten a ring by one, omit a common index on all six sides. Since
the four positions use at most four indices, such an index always
exists when the original side length exceeds four. -/
namespace KiwiLean.R404.Triangular.Switch.Wire
open Set Function

theorem shrink {r : ℕ} (hr : 5 ≤ r) (x : Fin 4 → Site) (inj : Injective x)
    (rad : ∀ i, hexRad (x i) = r+1) :
    ∃ y : Fin 4 → Site, Injective y ∧ (∀ i, hexRad (y i) = r) ∧ ∀ i, adjacent (x i) (y i) := by
  choose a t ht hxt using fun i => side_exists (rad i) (by omega)
  obtain ⟨g,gr,gap⟩ : ∃ g, g < r+1 ∧ ∀ i, t i ≠ g := by
    by_contra! h
    have le : Finset.range (r+1) ⊆ Finset.univ.image t := by
      intro g hg
      obtain ⟨i,hi⟩ := h g (Finset.mem_range.mp hg)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    have bad := (Finset.card_le_card le).trans Finset.card_image_le
    simp at bad
    omega
  let s (i : Fin 4) := if t i < g then t i else t i - 1
  have sm (i : Fin 4) : s i < r := by
    have := ht i
    have := gap i
    unfold s
    split <;> omega
  refine ⟨fun i => side (a i) r (s i),?_,fun i => side_rad _ (sm i).le,?_⟩
  · intro i j e
    obtain ⟨e₁,e₂⟩ := side_inj (sm i) (sm j) e
    have tt : t i = t j := by
      have := gap i
      have := gap j
      unfold s at e₂
      split_ifs at e₂ <;> omega
    apply inj
    rw [← hxt i,← hxt j,e₁,tt]
  · intro i
    rw [← hxt i]
    apply side_in
    have := gap i
    unfold s
    split <;> omega

theorem fan {m r : ℕ} (hm : 5 ≤ m) (hr : m ≤ r) (x : Fin 4 → Site)
    (inj : Injective x) (rad : ∀ i, hexRad (x i) = r) :
    ∃ (V : Fin 4 → Set Site) (z : Fin 4 → Site),
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i, V i ⊆ {q | m ≤ hexRad q ∧ hexRad q ≤ r}) ∧
      (∀ i, hexRad (z i) = m) ∧ ∀ i, Walk (V i) (z i) (x i) := by
  induction r,hr using Nat.le_induction generalizing x with
  | base =>
    refine ⟨fun i => {x i},x,?_,?_,rad,fun _ => Walk.refl rfl⟩
    · exact fun i j ne => Set.disjoint_singleton.mpr (inj.ne ne)
    · intro i q h
      rw [show q = x i from h]
      exact ⟨(rad i).ge,(rad i).le⟩
  | succ r hr ih =>
    obtain ⟨y,yi,yr,step⟩ := shrink (hm.trans hr) x inj rad
    obtain ⟨V,z,dis,zone,hz,w⟩ := ih y yi yr
    refine ⟨fun i => insert (x i) (V i),z,?_,?_,hz,
      fun i => (Walk.mono (subset_insert _ _) (w i)).tail (adjacent_symm (step i)) (mem_insert _ _)⟩
    · have off (i j) : x i ∉ V j := fun h =>
        (Nat.not_succ_le_self r) ((rad i).ge.trans (zone j h).2)
      intro i j ne
      apply Set.disjoint_left.mpr
      intro q qi qj
      rcases qi with rfl|h <;> rcases qj with eq|h'
      · exact ne (inj eq)
      · exact off _ _ h'
      · exact off _ _ (eq ▸ h)
      · exact Set.disjoint_left.mp (dis ne) h h'
    · intro i q h
      rcases h with rfl|h
      · exact ⟨hr.trans (by rw [rad]; omega),(rad i).le⟩
      · exact ⟨(zone i h).1,(zone i h).2.trans (Nat.le_succ _)⟩

end KiwiLean.R404.Triangular.Switch.Wire
