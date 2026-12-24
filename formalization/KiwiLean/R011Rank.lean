import KiwiLean.R011Pivots

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α]

private def FreeCols (A : Finset (Finset α)) (I : Finset α) : Prop :=
  ∀ (u : α → ℝ) (c : ℝ), (∀ a ∈ A, c + ∑ i ∈ a ∩ I, u i = 0) →
    ∀ i ∈ I, u i = 0

/-- Maximum number of coordinate columns independent modulo the constant functions. -/
noncomputable def rk (s : Finset α) (A : Finset (Finset α)) : ℕ := by
  classical
  exact (s.powerset.filter (FreeCols A)).sup card

variable {s I J : Finset α} {A : Finset (Finset α)} {x : α}

private theorem FreeCols.card_le (h : FreeCols A I) (hs : I ⊆ s) : I.card ≤ rk s A := by
  classical
  unfold rk
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hs, h⟩)

private theorem attain_rk (s : Finset α) (A : Finset (Finset α)) :
    ∃ I ⊆ s, FreeCols A I ∧ rk s A = I.card := by
  classical
  have ne : (s.powerset.filter (FreeCols A)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [FreeCols]⟩⟩
  obtain ⟨I, hi, he⟩ := exists_mem_eq_sup _ ne card
  obtain ⟨hs, h⟩ := mem_filter.mp hi
  exact ⟨I, mem_powerset.mp hs, h, he⟩

/-- Independent columns give linearly independent rows of the chart's coefficient
matrix, so no independent set can have more elements than the pivot set. -/
theorem Chart.rank {w : α → α → ℝ} {b : α → ℝ} (h : Chart s A I w b) :
    rk s A = I.card := by
  refine le_antisymm ?_ (FreeCols.card_le h.independent h.sub)
  obtain ⟨J, hj, free, eq⟩ := attain_rk s A
  rw [eq]
  have lin : LinearIndependent ℝ (fun j : J => fun i : I => w j i) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg
    let u (j : α) : ℝ := if h : j ∈ J then g ⟨j, h⟩ else 0
    have hu (j : J) : u j = g j := by simp [u]
    have hz (i : α) (hi : i ∈ I) : ∑ j ∈ J, u j * w j i = 0 := by
      have hh := congrFun hg (⟨i, hi⟩ : I)
      rw [← sum_coe_sort J]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hu] using hh
    have rel (a : Finset α) (ha : a ∈ A) :
        (∑ j ∈ a ∩ J, u j) = ∑ j ∈ J, u j * b j := by
      have he : a ∩ J = J.filter (fun j => j ∈ a) := by ext; simp [and_comm]
      calc
        _ = ∑ j ∈ J, u j * bit a j := by rw [he, sum_filter]; simp [bit, mul_ite]
        _ = ∑ j ∈ J, (u j * b j + ∑ i ∈ a ∩ I, u j * w j i) := by
          exact sum_congr rfl fun j hmem => by
            rw [h.repr a ha j (hj hmem), mul_add, mul_sum]
        _ = _ := by
          rw [sum_add_distrib, sum_comm (s := J),
            sum_eq_zero (s := a ∩ I) (fun i hi => hz i (mem_inter.mp hi).2), add_zero]
    intro j
    rw [← hu j]
    exact free u (-(∑ k ∈ J, u k * b k)) (fun a ha => by rw [rel a ha, neg_add_cancel]) _ j.2
  simpa only [Module.finrank_pi, Fintype.card_coe] using lin.fintype_card_le_finrank

private theorem FreeCols.of_project
    (h : FreeCols (A.image fun a => a.erase x) I) (hx : x ∉ I) : FreeCols A I := by
  intro u c hrel
  apply h u c
  intro a ha
  obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
  rw [erase_inter, erase_eq_of_notMem (by simp [hx])]
  exact hrel d hd

theorem rk_le_of_project :
    rk (s.erase x) (A.image fun a => a.erase x) ≤ rk s A := by
  obtain ⟨I, hi, h, eq⟩ := attain_rk (s.erase x) (A.image fun a => a.erase x)
  rw [eq]
  exact (h.of_project (fun hx => notMem_erase x s (hi hx))).card_le (hi.trans (erase_subset ..))

theorem rk_le_of_avoid :
    rk (s.erase x) (A.filter fun a => x ∉ a) ≤ rk s A := by
  obtain ⟨I, hi, h, eq⟩ := attain_rk (s.erase x) (A.filter fun a => x ∉ a)
  have f : FreeCols A I := fun u c hc => h u c fun a ha => hc a (mem_filter.mp ha).1
  rw [eq]
  exact f.card_le (hi.trans (erase_subset ..))

/-- If both sides of the coordinate cut occur, a basis on the zero slice
can be augmented by the cutting coordinate. -/
theorem rk_lt_of_avoid (hx : x ∈ s) (active : ∃ a ∈ A, x ∈ a)
    (absent : ∃ a ∈ A, x ∉ a) :
    rk (s.erase x) (A.filter fun a => x ∉ a) < rk s A := by
  obtain ⟨I, hi, h, eq⟩ := attain_rk (s.erase x) (A.filter fun a => x ∉ a)
  have hxI : x ∉ I := fun hx => notMem_erase x s (hi hx)
  have f : FreeCols A (insert x I) := by
    intro u c hc
    have hu : ∀ i ∈ I, u i = 0 := by
      apply h u c
      intro a ha
      obtain ⟨ha', hxa⟩ := mem_filter.mp ha
      simpa only [inter_insert_of_notMem hxa] using hc a ha'
    have hz (a : Finset α) : ∑ i ∈ a ∩ I, u i = 0 :=
      sum_eq_zero fun i h => hu i (mem_inter.mp h).2
    intro i hmem
    rcases mem_insert.mp hmem with rfl | hmem
    · obtain ⟨a, ha, hxa⟩ := active
      obtain ⟨d, hd, hxd⟩ := absent
      have ha' := hc a ha
      have hd' := hc d hd
      rw [inter_insert_of_mem hxa, sum_insert (by simp [hxI]), hz] at ha'
      rw [inter_insert_of_notMem hxd, hz] at hd'
      linarith only [ha', hd']
    · exact hu i hmem
  have hh := f.card_le (insert_subset hx (hi.trans (erase_subset ..)))
  rw [card_insert_of_notMem hxI] at hh
  omega

/-- Two points in a common projection fiber force the erased coefficient
to vanish in any affine relation. -/
theorem rk_lt_of_toggle (hx : x ∈ s) (toggle : ∃ a ∈ A, x ∉ a ∧ insert x a ∈ A) :
    rk (s.erase x) (A.image fun a => a.erase x) < rk s A := by
  obtain ⟨I, hi, h, eq⟩ := attain_rk (s.erase x) (A.image fun a => a.erase x)
  have hxI : x ∉ I := fun hx => notMem_erase x s (hi hx)
  have f : FreeCols A (insert x I) := by
    intro u c hc
    obtain ⟨a, ha, hxa, hia⟩ := toggle
    have hu : u x = 0 := by
      have ha' := hc a ha
      have hi' := hc (insert x a) hia
      rw [inter_insert_of_notMem hxa] at ha'
      rw [insert_inter_of_mem (mem_insert_self ..), inter_insert_of_notMem hxa,
        sum_insert (by simp [hxI])] at hi'
      linarith only [ha', hi']
    intro i hmem
    rcases mem_insert.mp hmem with hi' | hi'
    · exact hi' ▸ hu
    apply h.of_project hxI u c _ i hi'
    intro d hd
    have hh := hc d hd
    by_cases hxd : x ∈ d
    · rwa [inter_insert_of_mem hxd, sum_insert (by simp [hxI]), hu, zero_add] at hh
    · rwa [inter_insert_of_notMem hxd] at hh
  have hh := f.card_le (insert_subset hx (hi.trans (erase_subset ..)))
  rw [card_insert_of_notMem hxI] at hh
  omega

/-- Swapping a fixed coordinate for any other one in a uniform level shows
that all but the fixed column are independent modulo constants. -/
theorem rk_level {t : ℕ} (ht : 0 < t) (hn : t < s.card) :
    s.card ≤ rk s (s.powersetCard t) + 1 := by
  obtain ⟨x, hx⟩ := card_pos.mp (lt_trans ht hn)
  have f : FreeCols (s.powersetCard t) (s.erase x) := by
    intro u c hc i hi
    have hsize : t - 1 ≤ ((s.erase x).erase i).card := by
      rw [card_erase_of_mem hi, card_erase_of_mem hx]
      omega
    obtain ⟨d, hd, hcard⟩ := exists_subset_card_eq hsize
    have sub := hd.trans (erase_subset i (s.erase x))
    have hxd : x ∉ d := fun h => notMem_erase x s (sub h)
    have hid : i ∉ d := fun h => notMem_erase i _ (hd h)
    have level (j : α) (hj : j ∈ s) (hjd : j ∉ d) : insert j d ∈ s.powersetCard t := by
      exact mem_powersetCard.mpr ⟨insert_subset hj (sub.trans (erase_subset ..)),
        by rw [card_insert_of_notMem hjd, hcard]; omega⟩
    have h₁ := hc _ (level x hx hxd)
    have h₂ := hc _ (level i (mem_erase.mp hi).2 hid)
    rw [insert_inter_of_notMem (notMem_erase x s)] at h₁
    rw [insert_inter_of_mem hi, sum_insert (by simp [hid])] at h₂
    linarith only [h₁, h₂]
  have h := f.card_le (erase_subset x s)
  rw [card_erase_of_mem hx] at h
  omega

end KiwiLean.R011
