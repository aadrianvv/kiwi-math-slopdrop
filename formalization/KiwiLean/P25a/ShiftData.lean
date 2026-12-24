import KiwiLean.P25a.ShortCuts

/-! Simultaneous placement of all coordinates of one data tuple next
to its row marker. The fixed parameters are any finite exterior. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α τ : Type*} {G : GroupOn α} {I : ℚ ↪ α} {n : ℕ}

theorem shift_data [Finite τ] {D : Finset α} {E : Finset ℚ}
    (ind : OrbitIndiscernibleOn G I (↑E : Set ℚ)ᶜ D)
    (e : Fin n ↪o ℚ) (he : ∀ i, e i ∉ E) (i : Fin n)
    (x : τ → α) (hx : ∀ j, x j ∈ PersistentPatch G I)
    (C : ∀ j, SplitProfile G I (x j)) :
    ∃ (g : G) (r : Fin n ↪o ℚ), (∀ y ∈ D, g.val y = y) ∧ (∀ t, g.val (I (r t)) = I (e t)) ∧
      ∀ j, (∀ t, t ≤ i → r t ∈ (C j).L) ∧ (∀ t, i < t → r t ∈ (C j).R) := by
  classical
  choose l hl using fun j => ((C j).sides (hx j)).1
  choose u hu using fun j => ((C j).sides (hx j)).2.1
  obtain ⟨a,ha⟩ := Finite.exists_ge l
  obtain ⟨b,hb⟩ := Finite.exists_le u
  obtain ⟨P,hP,cP⟩ := ((Set.Iio_infinite (min a b)).sdiff E.finite_toSet).exists_subset_card_eq n
  obtain ⟨Q,hQ,cQ⟩ := ((Set.Ioi_infinite (max a b)).sdiff E.finite_toSet).exists_subset_card_eq n
  let p := P.orderEmbOfFin cP
  let q := Q.orderEmbOfFin cQ
  have pm (t : Fin n) : p t < min a b ∧ p t ∉ E := hP (P.orderEmbOfFin_mem cP t)
  have qm (t : Fin n) : max a b < q t ∧ q t ∉ E := hQ (Q.orderEmbOfFin_mem cQ t)
  let f (t : Fin n) := if t ≤ i then p t else q t
  have strict : StrictMono f := by
    intro s t lt
    by_cases h : s ≤ i
    · by_cases k : t ≤ i
      · simpa only [f,h,k,↓reduceIte] using p.strictMono lt
      · simp only [f,h,k,↓reduceIte]
        exact ((pm s).1.trans_le min_le_max).trans (qm t).1
    have k : ¬t ≤ i := fun j => h (lt.le.trans j)
    simpa only [f,h,k,↓reduceIte] using q.strictMono lt
  let r : Fin n ↪o ℚ := OrderEmbedding.ofStrictMono _ strict
  have left (t : Fin n) (le : t ≤ i) : r t = p t := by
    change f t = p t
    simp [f,le]
  have right (t : Fin n) (lt : i < t) : r t = q t := by
    change f t = q t
    simp [f,lt.not_ge]
  have off (t : Fin n) : r t ∉ E := by
    rcases le_or_gt t i with le|gt
    · rw [left t le]
      exact (pm _).2
    rw [right t gt]
    exact (qm _).2
  obtain ⟨g,hg,fg,d⟩ := ind n r e off he
  refine ⟨⟨g,hg⟩,r,fg,d,fun j => ⟨?_,?_⟩⟩
  · intro t h
    rw [left _ h]
    exact (C j).lower ((pm t).1.le.trans ((min_le_left ..).trans (ha j))) (hl j)
  · intro t h
    rw [right _ h]
    exact (C j).upper ((hb j).trans ((le_max_right ..).trans (qm t).1.le)) (hu j)

#print axioms shift_data
end KiwiLean.P25a
