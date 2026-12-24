import KiwiLean.R011Cube
import KiwiLean.R011GreedyExposure

namespace KiwiLean.R011

open Finset
variable {α : Type} [DecidableEq α] {s I T : Finset α} {A : Finset (Finset α)}
    {w : α → α → ℝ} {b : α → ℝ}

private theorem sum_bits (a U : Finset α) (u : α → ℝ) :
    (∑ x ∈ U, bit a x * u x) = ∑ x ∈ a ∩ U, u x := by
  have eq : U.filter (fun x => x ∈ a) = a ∩ U := by ext; simp [and_comm]
  rw [← eq, sum_filter]
  simp [bit, ite_mul]

/-- Every equation valid on the family annihilates each column of the chart. -/
private theorem column_zero (chart : Chart s A I w b) (ha : OnGround s A)
    (u : α → ℝ) (c : ℝ) (hc : ∀ a ∈ A, (∑ x ∈ a, u x) = c) :
    ∀ i ∈ I, (∑ x ∈ s, w x i * u x) = 0 := by
  apply chart.independent _ ((∑ x ∈ s, b x * u x) - c)
  intro a h
  have eq : (∑ x ∈ s, b x * u x) + (∑ i ∈ a ∩ I, ∑ x ∈ s, w x i * u x) = c := by
    rw [sum_comm (s := a ∩ I), ← sum_add_distrib, ← hc a h]
    calc
      _ = ∑ x ∈ s, bit a x * u x := sum_congr rfl fun x hx => by
        rw [chart.repr a h x hx, add_mul, sum_mul]
      _ = _ := by rw [sum_bits, inter_eq_left.mpr (ha a h)]
  linarith only [eq]

/-- On the fixed fiber a row meeting an unexposed pivot depends on it alone. -/
private theorem single_row (chart : Chart s A I w b) (ts : T ⊆ I)
    {x i : α} (xs : x ∈ s) (one : (fresh I T (w x)).card ≤ 1)
    (hi : i ∈ fresh I T (w x)) {a : Finset α} (ha : a ∈ A) :
    bit a x = b x + (∑ j ∈ a ∩ T, w x j) + bit a i * w x i := by
  rw [chart.repr a ha x xs, ← sum_bits, ← sum_inter_add_sum_sdiff I T,
    inter_eq_right.mpr ts, sum_bits, ← add_assoc]
  congr 1
  apply sum_eq_single_of_mem i (mem_sdiff.mpr ⟨(mem_fresh.mp hi).1, (mem_fresh.mp hi).2.1⟩)
  intro j hj ne
  have hz : w x j = 0 := by
    by_contra hn
    exact ne (card_le_one.mp one j
      (mem_fresh.mpr ⟨(mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2, hn⟩) i hi)
  rw [hz, mul_zero]

private theorem bit_values (a : Finset α) (x : α) : bit a x = 0 ∨ bit a x = 1 := by
  by_cases hx : x ∈ a <;> simp [bit, hx]

private theorem mem_of_bit_eq {a d : Finset α} {x : α} (eq : bit a x = bit d x) :
    x ∈ a ↔ x ∈ d := by
  by_cases hx : x ∈ a <;> simpa [bit, hx] using eq

private theorem binary_change {a d : Finset α} {x i : α} {z : ℝ}
    (hne : bit d i ≠ bit a i) (nz : z ≠ 0)
    (diff : bit d x - bit a x = (bit d i - bit a i) * z) :
    (z = 1 ∨ z = -1) ∧ bit a x + z * (1/2 - bit a i) = 1/2 := by
  have nx := sub_ne_zero.mp (diff.symm ▸ mul_ne_zero (sub_ne_zero.mpr hne) nz :
    bit d x - bit a x ≠ 0)
  rcases bit_values d i with hd | hd <;> rcases bit_values a i with ha | ha <;>
    rcases bit_values d x with hx | hx <;> rcases bit_values a x with hy | hy <;>
    simp [hd, ha, hx, hy] at hne nx diff ⊢ <;> constructor <;> first | left; linarith | right; linarith | linarith

/-- After fixing the exposed pivots, each remaining varying pivot gives a
disjoint signed direction. Centering those directions preserves every affine
equation of the original family. -/
theorem build_cube (chart : Chart s A I w b) (ha : OnGround s A) (ts : T ⊆ I)
    (term : ∀ j ∈ s, (fresh I T (w j)).card ≤ 1)
    {G : Finset (Finset α)} (ga : G ⊆ A) (gn : G.Nonempty)
    (fix : ∀ a ∈ G, ∀ b' ∈ G, a ∩ T = b' ∩ T) :
    ∃ J ⊆ I \ T, ∃ D p, Cube s A J D p ∧ G.card ≤ 2^J.card := by
  classical
  obtain ⟨a, ag⟩ := gn
  let J := I.filter fun i => ∃ d ∈ G, bit d i ≠ bit a i
  have ji : J ⊆ I := filter_subset ..
  have sub : J ⊆ I \ T := by
    intro i hi
    obtain ⟨ii,d,dg,ne⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨ii,fun it => ne ?_⟩
    have eq : i ∈ d ↔ i ∈ a := by
      simpa [it] using (show i ∈ d ∩ T ↔ i ∈ a ∩ T by rw [fix d dg a ag])
    simp [bit, eq]
  let D (i : α) := s.filter fun x => w x i ≠ 0
  let p (x : α) := bit a x + ∑ i ∈ J, w x i * (1/2 - bit a i)
  have fresh_of {i x : α} (hi : i ∈ J) (nz : w x i ≠ 0) : i ∈ fresh I T (w x) :=
    mem_fresh.mpr ⟨ji hi, (mem_sdiff.mp (sub hi)).2, nz⟩
  have unique {x i j : α} (xs : x ∈ s) (hi : i ∈ J) (hj : j ∈ J)
      (ni : w x i ≠ 0) (nj : w x j ≠ 0) : i = j :=
    card_le_one.mp (term x xs) i (fresh_of hi ni) j (fresh_of hj nj)
  have change (i : α) (hi : i ∈ J) (x : α) (hx : x ∈ D i) :
      (w x i = 1 ∨ w x i = -1) ∧ p x = 1/2 := by
    obtain ⟨xs,nz⟩ := mem_filter.mp hx
    obtain ⟨_,d,dg,ne⟩ := mem_filter.mp hi
    have row {z} (hz : z ∈ A) := single_row chart ts xs (term x xs) (fresh_of hi nz) hz
    unfold p
    rw [sum_eq_single_of_mem i hi (fun j hj hji => by
      have hz : w x j = 0 := by
        by_contra hn
        exact hji (unique xs hj hi hn nz)
      rw [hz,zero_mul])]
    apply binary_change ne nz
    rw [row (ga dg), row (ga ag), fix d dg a ag]
    ring
  refine ⟨J,sub,D,p,⟨fun _ _ => filter_subset ..,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hxi hxj
    exact ne (unique (mem_filter.mp hxi).1 hi hj (mem_filter.mp hxi).2 (mem_filter.mp hxj).2)
  · intro x xs
    by_cases h : ∃ i ∈ J, w x i ≠ 0
    · obtain ⟨i,hi,nz⟩ := h
      rw [(change i hi x (mem_filter.mpr ⟨xs,nz⟩)).2]
      norm_num
    push Not at h
    unfold p
    rw [sum_eq_zero (fun i hi => by rw [h i hi, zero_mul]), add_zero]
    rcases bit_values a x with hx | hx <;> simp [hx]
  · exact fun i hi x hx => (change i hi x hx).2
  · intro u c hc
    simp only [p, add_mul, sum_mul, sum_add_distrib]
    rw [sum_bits, inter_eq_left.mpr (ha a (ga ag)), hc a (ga ag), sum_comm]
    suffices (∑ i ∈ J, ∑ x ∈ s, w x i * (1/2 - bit a i) * u x) = 0 by rw [this,add_zero]
    apply sum_eq_zero
    intro i hi
    simp_rw [mul_right_comm (w _ i) (1/2 - bit a i)]
    rw [← sum_mul, column_zero chart ha u c hc i (ji hi), zero_mul]
  · intro i hi
    have ii := ji hi
    refine ⟨⟨i,mem_filter.mpr ⟨chart.sub ii,by simp [chart.pivot i ii i ii]⟩⟩,
      fun x => w x i,fun x hx => (change i hi x hx).1,?_⟩
    intro u c hc
    rw [← column_zero chart ha u c hc i ii]
    apply sum_subset (filter_subset ..)
    intro x hx hn
    have hz : w x i = 0 := by
      by_contra nz
      exact hn (mem_filter.mpr ⟨hx,nz⟩)
    simp [hz]
  · rw [← card_powerset]
    apply card_le_card_of_injOn (fun d => d ∩ J) (fun d _ => mem_powerset.mpr inter_subset_right)
    intro d dg e eg eq
    change d ∩ J = e ∩ J at eq
    have de : d ∩ I = e ∩ I := by
      ext i
      by_cases ii : i ∈ I
      · by_cases ij : i ∈ J
        · simpa [ii,ij] using (show i ∈ d ∩ J ↔ i ∈ e ∩ J by rw [eq])
        have same (z) (zg : z ∈ G) : bit z i = bit a i :=
          by_contra fun ne => ij (mem_filter.mpr ⟨ii,z,zg,ne⟩)
        have h := (same d dg).trans (same e eg).symm
        simpa [ii] using mem_of_bit_eq h
      · simp [ii]
    ext x
    by_cases xs : x ∈ s
    · have h : bit d x = bit e x := by rw [chart.repr d (ga dg) x xs,chart.repr e (ga eg) x xs,de]
      exact mem_of_bit_eq h
    · simp [show x ∉ d from fun hx => xs (ha d (ga dg) hx),
        show x ∉ e from fun hx => xs (ha e (ga eg) hx)]

#print axioms build_cube
end KiwiLean.R011
