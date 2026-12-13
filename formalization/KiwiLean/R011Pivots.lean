import KiwiLean.R011Chart

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α]

/-- A maximal set of coordinates independent modulo constants determines every
coordinate on the specified ground set. -/
private theorem selectChart (s : Finset α) (A : Finset (Finset α)) :
    ∃ I w b, Chart s A I w b := by
  classical
  let free (I : Finset α) := ∀ (u : α → ℝ) (c : ℝ),
    (∀ a ∈ A, c + ∑ i ∈ a ∩ I, u i = 0) → ∀ i ∈ I, u i = 0
  have ne : (s.powerset.filter free).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [free]⟩⟩
  obtain ⟨I, hI, hmax⟩ := exists_max_image _ card ne
  obtain ⟨hsub, hfree⟩ := mem_filter.mp hI
  replace hsub := mem_powerset.mp hsub
  have row (j : α) : ∃ (u : α → ℝ) (c : ℝ),
      (∀ a ∈ A, j ∈ s → bit a j = c + ∑ i ∈ a ∩ I, u i) ∧
      (j ∈ I → ∀ i ∈ I, u i = if i = j then 1 else 0) := by
    by_cases hj : j ∈ I
    · refine ⟨fun i => if i = j then 1 else 0, 0, ?_, fun _ _ _ => rfl⟩
      intro a _ _
      simp [bit, hj]
    by_cases hs : j ∈ s
    · have hnot : ¬free (insert j I) := by
        intro h
        have hle := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs hsub), h⟩)
        rw [card_insert_of_notMem hj] at hle
        omega
      simp only [free, not_forall] at hnot
      obtain ⟨u, c, hrel, k, hk, hk0⟩ := hnot
      have rel (a : Finset α) (ha : a ∈ A) :
          c + (bit a j * u j + ∑ i ∈ a ∩ I, u i) = 0 := by
        have h := hrel a ha
        by_cases hja : j ∈ a
        · rw [inter_insert_of_mem hja, sum_insert (by simp [hj])] at h
          simpa [bit, hja] using h
        · rw [inter_insert_of_notMem hja] at h
          simpa [bit, hja] using h
      have hn : u j ≠ 0 := by
        intro hz
        apply hk0
        rcases mem_insert.mp hk with rfl | hk'
        · exact hz
        · exact hfree u c (fun a ha => by simpa [hz] using rel a ha) _ hk'
      refine ⟨fun i => -u i / u j, -c / u j, ?_, fun h => (hj h).elim⟩
      intro a ha _
      rw [← sum_div, sum_neg_distrib, ← add_div, eq_div_iff hn]
      linarith only [rel a ha]
    · exact ⟨fun _ => 0, 0, fun _ _ h => (hs h).elim, fun h => (hj h).elim⟩
  choose w b h using row
  exact ⟨I, w, b, hsub, fun a ha j hj => (h j).1 a ha hj,
    fun j hj => (h j).2 hj, hfree⟩

variable {s I J : Finset α} {A B : Finset (Finset α)}
    {w v : α → α → ℝ} {b c : α → ℝ} {t : ℕ}

private theorem Chart.dot (H : Chart s A I w b) (hB : OnGround s B)
    (cross : Cross A B t) {a d : Finset α} (ha : a ∈ A) (hd : d ∈ B) :
    (∑ j ∈ d, b j) + (∑ i ∈ a ∩ I, ∑ j ∈ d, w j i) = t := by
  rw [sum_comm (s := a ∩ I), ← sum_add_distrib]
  calc
    _ = ∑ j ∈ d, bit a j := sum_congr rfl fun j hj => (H.repr a ha j (hB d hd hj)).symm
    _ = ((a ∩ d).card : ℝ) := by
      have h : d.filter (fun j => j ∈ a) = a ∩ d := by ext; simp [and_comm]
      simp only [bit, ← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]
    _ = t := by rw [cross a ha d hd]

/-- Each varying direction of a chart annihilates every member of the other family. -/
theorem Chart.orthogonal (H : Chart s A I w b) (hB : OnGround s B)
    (cross : Cross A B t) :
    ∀ i ∈ I, ∀ b' ∈ B, (∑ j ∈ b', w j i) = 0 := by
  intro i hi d hd
  refine H.independent (fun k => ∑ j ∈ d, w j k) ((∑ j ∈ d, b j) - t) ?_ i hi
  intro a ha
  linarith only [H.dot hB cross ha hd]

private theorem split_sum {d : Finset α} (hd : d ⊆ s) (I : Finset α) (u : α → ℝ) :
    (∑ j ∈ d, u j) = (∑ j ∈ d ∩ I, u j) + ∑ j ∈ d ∩ (s \ I), u j := by
  have h : d ∩ (s \ I) = d \ I := by
    ext j
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hd h.1, h.2⟩⟩
  rw [h, sum_inter_add_sum_sdiff]

/-- Every linear combination of coordinates seen by a chart is affine in its pivots. -/
private theorem Chart.weighted (K : Chart s B J v c) {d : Finset α}
    (hd : d ∈ B) (u : α → ℝ) :
    (∑ j ∈ d ∩ s, u j) =
      (∑ j ∈ s, c j * u j) + ∑ k ∈ d ∩ J, ∑ j ∈ s, v j k * u j := by
  have h : d ∩ s = s.filter (fun j => j ∈ d) := by ext; simp [and_comm]
  calc
    _ = ∑ j ∈ s, bit d j * u j := by rw [h, sum_filter]; simp [bit, ite_mul]
    _ = ∑ j ∈ s, (c j * u j + ∑ k ∈ d ∩ J, v j k * u j) := by
      exact sum_congr rfl fun j hj => by rw [K.repr d hd j hj, add_mul, sum_mul]
    _ = _ := by rw [sum_add_distrib, sum_comm (s := s)]

/-- Orthogonality recovers each missing coordinate from those outside I. -/
private theorem extendChart (H : Chart s A I w b) (K : Chart (s \ I) B J v c)
    (hB : OnGround s B) (cross : Cross A B t) :
    ∃ v' c', Chart s B J v' c' := by
  let v' (i k : α) := if i ∈ I then -(∑ j ∈ s \ I, v j k * w j i) else v i k
  let c' (i : α) := if i ∈ I then -(∑ j ∈ s \ I, c j * w j i) else c i
  refine ⟨v', c', K.sub.trans sdiff_subset, ?_, ?_, K.independent⟩
  · intro d hd i hi
    by_cases h : i ∈ I
    · have horth := H.orthogonal hB cross i h d hd
      have hid : (∑ j ∈ d ∩ I, w j i) = bit d i := by
        calc
          _ = ∑ j ∈ d ∩ I, if i = j then (1 : ℝ) else 0 :=
            sum_congr rfl fun j hj => H.pivot j (mem_inter.mp hj).2 i h
          _ = bit d i := by simp [bit, h]
      rw [split_sum (hB d hd) I, hid, K.weighted hd (fun j => w j i)] at horth
      simp only [c', v', ite_eq_left h, sum_neg_distrib]
      linarith only [horth]
    · simpa only [c', v', ite_eq_right h] using K.repr d hd i (mem_sdiff.mpr ⟨hi, h⟩)
  · intro j hj i hi
    simp only [v', ite_eq_right (mem_sdiff.mp (K.sub hj)).2, K.pivot j hj i hi]

/-- The nonzero constant intersection imposes an additional affine constraint
on the complementary coordinates. -/
private theorem complement_relation (H : Chart s A I w b) (ha : A.Nonempty)
    (hB : OnGround s B) (cross : Cross A B t) :
    ∀ d ∈ B, (∑ j ∈ d ∩ (s \ I), b j) = t := by
  obtain ⟨a, ha⟩ := ha
  have hzero (j : α) (hj : j ∈ I) : b j = 0 := by
    have repr := H.repr a ha j (H.sub hj)
    have h : (∑ i ∈ a ∩ I, w j i) = bit a j := by
      calc
        _ = ∑ i ∈ a ∩ I, if i = j then (1 : ℝ) else 0 :=
          sum_congr rfl fun i hi => H.pivot j hj i (mem_inter.mp hi).2
        _ = bit a j := by simp [bit, hj]
    rw [h] at repr
    linarith only [repr]
  intro d hd
  have h := H.dot hB cross ha hd
  rw [sum_eq_zero (s := a ∩ I) (fun i hi =>
    H.orthogonal hB cross i (mem_inter.mp hi).2 d hd), add_zero,
    split_sum (hB d hd) I, sum_eq_zero (s := d ∩ I)
      (fun j hj => hzero j (mem_inter.mp hj).2), zero_add] at h
  exact h

theorem exists_disjoint_charts (s : Finset α) (A B : Finset (Finset α))
    (t : ℕ) (ht : 0 < t) (ha : A.Nonempty) (hb : B.Nonempty)
    (hA : OnGround s A) (hB : OnGround s B) (cross : Cross A B t) :
    ∃ I J w b v c, Chart s A I w b ∧ Chart s B J v c ∧
      Disjoint I J ∧ I.card + J.card < s.card := by
  have _ := hA  -- Kept for symmetry. The chart of A uses only its coordinates in s.
  obtain ⟨I, w, b, H⟩ := selectChart s A
  obtain ⟨J, v, c, K⟩ := selectChart (s \ I) B
  obtain ⟨v', c', K'⟩ := extendChart H K hB cross
  refine ⟨I, J, w, b, v', c', H, K', disjoint_left.mpr
    (fun _ hi hj => (mem_sdiff.mp (K.sub hj)).2 hi), ?_⟩
  have hlt : J.card < (s \ I).card := by
    by_contra! hle
    have eq := eq_of_subset_of_card_le K.sub hle
    have h := complement_relation H ha hB cross
    rw [← eq] at h
    have hz := K.independent b (-(t : ℝ)) (fun d hd => by rw [h d hd, neg_add_cancel])
    obtain ⟨d, hd⟩ := hb
    have ht0 := h d hd
    rw [sum_eq_zero (fun j hj => hz j (mem_inter.mp hj).2)] at ht0
    exact (Nat.cast_ne_zero.mpr ht.ne') ht0.symm
  rw [card_sdiff_of_subset H.sub] at hlt
  omega

end KiwiLean.R011
