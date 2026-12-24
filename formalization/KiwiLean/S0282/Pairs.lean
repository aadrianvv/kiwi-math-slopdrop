module

public import KiwiLean.S0282.ShortVectors
public import KiwiLean.S0282.Selection
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

def intMod (q : ℕ) {d : ℕ} (x : Fin d → ℤ) : Fin d → ZMod q :=
  fun j ↦ (x j : ZMod q)

def pairFiber {q ℓ d : ℕ} [NeZero q] (x y : Fin d → ℤ) :
    Finset (Fin ℓ → Fin d → ZMod q) := by
  classical
  exact Finset.univ.filter fun H ↦ syndromeInt H x = syndromeInt H y

def sameCellBadTotal {q ℓ d : ℕ} [NeZero q] (H : Fin ℓ → Fin d → ZMod q)
    {α : Type*} [DecidableEq α] (f : α → Fin d → ℤ) (B : Finset (α × α)) : ℕ := by
  classical
  exact ∑ s : Fin ℓ → ZMod q, (sameCellBad (fun a ↦ syndromeInt H (f a)) B s).card

lemma sum_common_syndrome_ite {q ℓ d : ℕ} [NeZero q]
    (H : Fin ℓ → Fin d → ZMod q) (x y : Fin d → ℤ) :
    ∑ s : Fin ℓ → ZMod q,
      (if syndromeInt H x = s ∧ syndromeInt H y = s then 1 else 0) =
    if syndromeInt H x = syndromeInt H y then 1 else 0 := by
  classical
  by_cases h : syndromeInt H x = syndromeInt H y
  · rw [ite_eq_left h]
    have h' : syndromeInt H y = syndromeInt H x := h.symm
    have hsum := Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset (Fin ℓ → ZMod q)))
      (f := fun s ↦ if syndromeInt H x = s ∧ syndromeInt H y = s then 1 else 0)
      (syndromeInt H x) (Finset.mem_univ _) (by
        intro s _ hs
        rw [ite_eq_right]
        intro hb
        exact hs hb.1.symm)
    rw [hsum]
    exact ite_eq_left ⟨rfl, h'⟩
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro s _
    split_ifs with hs
    · exact (h (hs.1.trans hs.2.symm)).elim
    · rfl

lemma sum_sameCellBadTotal {q ℓ d : ℕ} [NeZero q]
    {α : Type*} [DecidableEq α] (f : α → Fin d → ℤ) (B : Finset (α × α)) :
    ∑ H : Fin ℓ → Fin d → ZMod q, sameCellBadTotal H f B =
      ∑ p ∈ B, (pairFiber (q := q) (ℓ := ℓ) (f p.1) (f p.2)).card := by
  classical
  simp only [sameCellBadTotal, sameCellBad, pairFiber, Finset.card_filter]
  calc
    _ = ∑ H : Fin ℓ → Fin d → ZMod q, ∑ p ∈ B, ∑ s : Fin ℓ → ZMod q,
        (if syndromeInt H (f p.1) = s ∧ syndromeInt H (f p.2) = s then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro H _
      rw [Finset.sum_comm]
    _ = ∑ H : Fin ℓ → Fin d → ZMod q, ∑ p ∈ B,
        (if syndromeInt H (f p.1) = syndromeInt H (f p.2) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro H _
      apply Finset.sum_congr rfl
      intro p _
      exact sum_common_syndrome_ite H (f p.1) (f p.2)
    _ = _ := Finset.sum_comm

lemma card_pairFiber_mul_of_ne {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    {x y : Fin d → ℤ} (hxy : x ≠ y) (hbox : ∀ j, |x j - y j| < (q : ℤ)) :
    (pairFiber (q := q) (ℓ := ℓ) x y).card * q ^ ℓ = q ^ (ℓ * d) := by
  classical
  have hmod : intMod q (x - y) ≠ 0 := by
    intro hzero
    apply hxy
    funext j
    by_contra hne
    have hz : x j - y j ≠ 0 := sub_ne_zero.mpr hne
    have hcast := intCast_ne_zero_of_abs_lt hz (hbox j)
    apply hcast
    have hj := congrFun hzero j
    simpa [intMod] using hj
  have hfilter : pairFiber (q := q) (ℓ := ℓ) x y =
      Finset.univ.filter fun H : Fin ℓ → Fin d → ZMod q ↦
        syndrome H (intMod q (x - y)) = 0 := by
    ext H
    simp only [pairFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    change syndromeInt H x = syndromeInt H y ↔ syndromeInt H (x - y) = 0
    rw [syndromeInt_sub, sub_eq_zero]
  rw [hfilter]
  exact card_filter_syndrome_eq_zero_mul hmod

lemma card_pairFiber_self {q ℓ d : ℕ} [NeZero q] (x : Fin d → ℤ) :
    (pairFiber (q := q) (ℓ := ℓ) x x).card = q ^ (ℓ * d) := by
  classical
  simp [pairFiber, ZMod.card, ← pow_mul, Nat.mul_comm]

lemma four_card_filter_gt_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) {A : ℝ} (hA : 0 < A) (hf : ∀ i, 0 ≤ f i)
    (havg : ∑ i, f i ≤ (Fintype.card ι : ℝ) * A) :
    4 * (Finset.univ.filter fun i ↦ 4 * A < f i).card < Fintype.card ι := by
  classical
  let bad := Finset.univ.filter fun i ↦ 4 * A < f i
  change 4 * bad.card < Fintype.card ι
  by_cases hb : bad.Nonempty
  · have hlt : ∑ _i ∈ bad, 4 * A < ∑ i ∈ bad, f i := by
      apply Finset.sum_lt_sum_of_nonempty hb
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hconst : ∑ _i ∈ bad, (4 * A) = (bad.card : ℝ) * (4 * A) := by
      simp [nsmul_eq_mul]
    rw [hconst] at hlt
    have htotal : ∑ i ∈ bad, f i ≤ ∑ i, f i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro i _ _
        exact hf i
    have hreal : (bad.card : ℝ) * 4 < (Fintype.card ι : ℝ) := by
      apply (mul_lt_mul_iff_left₀ hA).mp
      calc
        (bad.card : ℝ) * 4 * A = (bad.card : ℝ) * (4 * A) := by ring
        _ < ∑ i, f i := hlt.trans_le htotal
        _ ≤ (Fintype.card ι : ℝ) * A := havg
    have hnat : bad.card * 4 < Fintype.card ι := by
      exact_mod_cast hreal
    simpa [Nat.mul_comm] using hnat
  · have hempty : bad = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
    have hcard : 0 < Fintype.card ι := Fintype.card_pos
    simp [hempty, hcard]

lemma exists_not_mem_and_le_four_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    (Bad : Finset ι) (f : ι → ℝ) {A : ℝ} (hA : 0 < A) (hf : ∀ i, 0 ≤ f i)
    (havg : ∑ i, f i ≤ (Fintype.card ι : ℝ) * A)
    (hBad : 4 * Bad.card < Fintype.card ι) :
    ∃ i, i ∉ Bad ∧ f i ≤ 4 * A := by
  classical
  let marked := Finset.univ.filter fun i ↦ 4 * A < f i
  have hmarked : 4 * marked.card < Fintype.card ι := by
    exact four_card_filter_gt_lt f hA hf havg
  have hunion : (Bad ∪ marked).card < Fintype.card ι := by
    have hle := Finset.card_union_le Bad marked
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Bad ∪ marked) (t := (Finset.univ : Finset ι)) (by simpa using hunion)
  refine ⟨i, ?_, ?_⟩
  · intro h
    apply hi
    exact Finset.mem_union_left _ h
  · by_contra hle
    apply hi
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hle⟩

def sameCellBadIntTotal {q ℓ d : ℕ} [NeZero q] (H : Fin ℓ → Fin d → ZMod q)
    (B : Finset ((Fin d → ℤ) × (Fin d → ℤ))) : ℕ := by
  classical
  exact sameCellBadTotal H (fun x ↦ x) B

lemma sum_sameCellBadIntTotal {q ℓ d : ℕ} [NeZero q]
    (B : Finset ((Fin d → ℤ) × (Fin d → ℤ))) :
    ∑ H : Fin ℓ → Fin d → ZMod q, sameCellBadIntTotal H B =
      ∑ p ∈ B, (pairFiber (q := q) (ℓ := ℓ) p.1 p.2).card := by
  classical
  simpa [sameCellBadIntTotal] using
    (sum_sameCellBadTotal (q := q) (ℓ := ℓ) (fun x : Fin d → ℤ ↦ x) B)

def diagonalPairs {α : Type*} [DecidableEq α] (B : Finset (α × α)) : Finset (α × α) :=
  B.filter fun p ↦ p.1 = p.2

lemma card_diagonalPairs_le {α : Type*} [DecidableEq α]
    (E : Finset α) (B : Finset (α × α)) (hB : B ⊆ E ×ˢ E) :
    (diagonalPairs B).card ≤ E.card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    have hpB := (Finset.mem_filter.mp hp).1
    exact (Finset.mem_product.mp (hB hpB)).1
  · intro p hp q hq hpq
    apply Prod.ext
    · exact hpq
    · have hp' : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      have hq' : q.1 = q.2 := (Finset.mem_filter.mp hq).2
      rw [← hp', ← hq']
      exact hpq

lemma sum_sameCellBadIntTotal_le {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    (E : Finset (Fin d → ℤ)) (B : Finset ((Fin d → ℤ) × (Fin d → ℤ))) (η : ℝ)
    (hB : B ⊆ E ×ˢ E) (hbox : ∀ x ∈ E, ∀ y ∈ E, ∀ j, |x j - y j| < (q : ℤ))
    (hBcard : (B.card : ℝ) ≤ η * (E.card : ℝ) ^ 2) :
    ∑ H : Fin ℓ → Fin d → ZMod q, (sameCellBadIntTotal H B : ℝ) ≤
      (q : ℝ) ^ (ℓ * d) * (η * (E.card : ℝ) ^ 2 / (q : ℝ) ^ ℓ + (E.card : ℝ)) := by
  classical
  let Q : ℝ := (q : ℝ) ^ ℓ
  let T : ℝ := (q : ℝ) ^ (ℓ * d)
  let diag := diagonalPairs B
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hpoint : ∀ p ∈ B, (pairFiber (q := q) (ℓ := ℓ) p.1 p.2).card ≤
      T / Q + if p.1 = p.2 then T else 0 := by
    intro p hp
    rcases p with ⟨x, y⟩
    have hpE := hB hp
    have hx : x ∈ E := (Finset.mem_product.mp hpE).1
    have hy : y ∈ E := (Finset.mem_product.mp hpE).2
    by_cases hxy : x = y
    · subst y
      have hfiberNat : (pairFiber (q := q) (ℓ := ℓ) x x).card = q ^ (ℓ * d) :=
        card_pairFiber_self x
      have hfiber : ((pairFiber (q := q) (ℓ := ℓ) x x).card : ℝ) = T := by
        dsimp [T]
        exact_mod_cast hfiberNat
      rw [hfiber, ite_eq_left rfl]
      have hdiv : 0 ≤ T / Q := div_nonneg hT hQ.le
      linarith
    · have hfiberNat := card_pairFiber_mul_of_ne (q := q) (ℓ := ℓ) hxy (hbox x hx y hy)
      have hfiber : ((pairFiber (q := q) (ℓ := ℓ) x y).card : ℝ) = T / Q := by
        apply (eq_div_iff hQ.ne').2
        dsimp [T, Q]
        exact_mod_cast hfiberNat
      rw [hfiber, ite_eq_right hxy]
      simp
  have hconst : ∑ _p ∈ B, T / Q = (B.card : ℝ) * (T / Q) := by
    simp [nsmul_eq_mul]
  have hite : ∑ p ∈ B, (if p.1 = p.2 then T else 0) = (diag.card : ℝ) * T := by
    rw [← Finset.sum_filter]
    simp [diag, diagonalPairs, nsmul_eq_mul]
  have hdiagcard : (diag.card : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast card_diagonalPairs_le E B hB
  have hfinal : ∑ H : Fin ℓ → Fin d → ZMod q, (sameCellBadIntTotal H B : ℝ) ≤
      T * (η * (E.card : ℝ) ^ 2 / Q + (E.card : ℝ)) := by
    calc
      ∑ H : Fin ℓ → Fin d → ZMod q, (sameCellBadIntTotal H B : ℝ) =
          ∑ p ∈ B, ((pairFiber (q := q) (ℓ := ℓ) p.1 p.2).card : ℝ) := by
        exact_mod_cast sum_sameCellBadIntTotal (q := q) (ℓ := ℓ) B
      _ ≤ ∑ p ∈ B, (T / Q + if p.1 = p.2 then T else 0) := by
        apply Finset.sum_le_sum
        intro p hp
        exact hpoint p hp
      _ = (B.card : ℝ) * (T / Q) + (diag.card : ℝ) * T := by
        rw [Finset.sum_add_distrib, hconst, hite]
      _ ≤ (η * (E.card : ℝ) ^ 2) * (T / Q) + (E.card : ℝ) * T := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hBcard (div_nonneg hT hQ.le)
        · exact mul_le_mul_of_nonneg_right hdiagcard hT
      _ = T * (η * (E.card : ℝ) ^ 2 / Q + (E.card : ℝ)) := by
        field_simp
  simpa [T, Q] using hfinal

lemma exists_kernel_and_sameCellBad_le {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    (E : Finset (Fin d → ℤ)) (B : Finset ((Fin d → ℤ) × (Fin d → ℤ))) (η : ℝ)
    {t : ℕ} (hE : 0 < E.card) (hη : 0 ≤ η) (hd : 0 < d)
    (hB : B ⊆ E ×ˢ E) (hbox : ∀ x ∈ E, ∀ y ∈ E, ∀ j, |x j - y j| < (q : ℤ))
    (hBcard : (B.card : ℝ) ≤ η * (E.card : ℝ) ^ 2)
    (hkernel : 4 * (t + 1) * (d * q) ^ t < q ^ ℓ) :
    ∃ H : Fin ℓ → Fin d → ZMod q, NoShortKernel H t ∧
      (sameCellBadIntTotal H B : ℝ) ≤
        4 * (η * (E.card : ℝ) ^ 2 / (q : ℝ) ^ ℓ + (E.card : ℝ)) := by
  classical
  let M := Fin ℓ → Fin d → ZMod q
  let A : ℝ := η * (E.card : ℝ) ^ 2 / (q : ℝ) ^ ℓ + (E.card : ℝ)
  let Bad : Finset M := syndromeFailures (shortVectors (ZMod q) (d := d) t)
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hQ : (0 : ℝ) < (q : ℝ) ^ ℓ := by positivity
  have hN : (0 : ℝ) < E.card := by exact_mod_cast hE
  have hA : 0 < A := by
    dsimp [A]
    have hfirst : 0 ≤ η * (E.card : ℝ) ^ 2 / (q : ℝ) ^ ℓ := by positivity
    linarith
  have hcardM : (Fintype.card M : ℝ) = (q : ℝ) ^ (ℓ * d) := by
    simp [M, ZMod.card, ← pow_mul, Nat.mul_comm]
  have havg : ∑ H : M, (sameCellBadIntTotal H B : ℝ) ≤ (Fintype.card M : ℝ) * A := by
    rw [hcardM]
    simpa [A] using sum_sameCellBadIntTotal_le (q := q) (ℓ := ℓ) E B η hB hbox hBcard
  have hshort := card_shortVectors_zmod_le (q := q) (d := d) hq hd t
  have hfour : 4 * (shortVectors (ZMod q) (d := d) t).card < q ^ ℓ := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 hshort)
    simpa [Nat.mul_assoc] using hkernel
  have hBad : 4 * Bad.card < Fintype.card M := by
    have hfail := four_card_syndromeFailures_lt (ℓ := ℓ)
      (shortVectors (ZMod q) (d := d) t) (by
        intro x hx
        exact (Finset.mem_filter.mp hx).2.1) hfour
    have hcardMNat : Fintype.card M = q ^ (ℓ * d) := by
      simp [M, ZMod.card, ← pow_mul, Nat.mul_comm]
    rw [hcardMNat]
    exact hfail
  obtain ⟨H, hHBad, hHZ⟩ := exists_not_mem_and_le_four_mul Bad
    (fun H : M ↦ (sameCellBadIntTotal H B : ℝ)) hA (by intro H; positivity) havg hBad
  refine ⟨H, ?_, hHZ⟩
  intro x hs hx
  by_contra hweight
  have hle : coordWeight x ≤ t := Nat.le_of_not_gt hweight
  have hxmem : x ∈ shortVectors (ZMod q) (d := d) t := by
    simp [shortVectors, hx, hle]
  apply hHBad
  change H ∈ (shortVectors (ZMod q) (d := d) t).biUnion fun x ↦
    Finset.univ.filter fun H ↦ syndrome H x = 0
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hxmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact hs

lemma exists_large_syndrome_cell_of_random {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    (E : Finset (Fin d → ℤ)) (B : Finset ((Fin d → ℤ) × (Fin d → ℤ))) (η : ℝ)
    {t : ℕ} (hE : 0 < E.card) (hη : 0 ≤ η) (hd : 0 < d)
    (hB : B ⊆ E ×ˢ E) (hbox : ∀ x ∈ E, ∀ y ∈ E, ∀ j, |x j - y j| < (q : ℤ))
    (hBcard : (B.card : ℝ) ≤ η * (E.card : ℝ) ^ 2)
    (hkernel : 4 * (t + 1) * (d * q) ^ t < q ^ ℓ) :
    ∃ H : Fin ℓ → Fin d → ZMod q, ∃ s : Fin ℓ → ZMod q, NoShortKernel H t ∧
      (E.card : ℝ) / (2 * (q : ℝ) ^ ℓ) ≤ (cell E (syndromeInt H) s).card ∧
      (sameCellBad (syndromeInt H) B s).card ≤
        8 * (η + (q : ℝ) ^ ℓ / (E.card : ℝ)) * ((cell E (syndromeInt H) s).card : ℝ) ^ 2 := by
  classical
  obtain ⟨H, hker, hHZ⟩ := exists_kernel_and_sameCellBad_le E B η hE hη hd hB hbox hBcard hkernel
  have hι : 0 < Fintype.card (Fin ℓ → ZMod q) := Fintype.card_pos
  have hNZ : (E.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hE)
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hQZ : (q : ℝ) ^ ℓ ≠ 0 := by positivity
  have hHZ' : (∑ s : Fin ℓ → ZMod q, (sameCellBad (syndromeInt H) B s).card : ℝ) ≤
      4 * (η * (E.card : ℝ) ^ 2 / (q : ℝ) ^ ℓ + (E.card : ℝ)) := by
    simpa [sameCellBadIntTotal, sameCellBadTotal, Nat.cast_sum] using hHZ
  have hbad : ∑ s : Fin ℓ → ZMod q, ((sameCellBad (syndromeInt H) B s).card : ℝ) ≤
      4 * (η + (Fintype.card (Fin ℓ → ZMod q) : ℝ) / (E.card : ℝ)) *
        (E.card : ℝ) ^ 2 / (Fintype.card (Fin ℓ → ZMod q) : ℝ) := by
    have hcardQ : (Fintype.card (Fin ℓ → ZMod q) : ℝ) = (q : ℝ) ^ ℓ := by
      simp [ZMod.card]
    rw [hcardQ]
    refine hHZ'.trans_eq ?_
    field_simp
  obtain ⟨s, hs, hbs⟩ := exists_large_syndrome_cell E (syndromeInt H) B η hE hι hη hbad
  refine ⟨H, s, hker, ?_, ?_⟩
  · simpa [ZMod.card] using hs
  · simpa [ZMod.card] using hbs

end

end KiwiLean.S0282
