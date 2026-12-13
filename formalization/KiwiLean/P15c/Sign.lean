import KiwiLean.P15c.Blocks
import KiwiLean.P15c.Condition
import KiwiLean.P15c.DigitsBox

/-! The common sign of the critical first-difference sums in §4. -/
namespace KiwiLean.P15c
open Finset
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {s t m q h : ℕ} {a : Fin s → ℕ} {c : Fin s → ℕ → Module.Dual F V}

namespace Sign

/-- Prefix lengths at a corner of the box of successive differences. -/
private def corner (h : ℕ) (a : Fin s → ℕ) (E : Finset (Fin s)) (j : Fin s) :=
  if j ∈ E then a j else a j - h

/-- Telescope in each coordinate, then expand the product by inclusion-exclusion. -/
private lemma expand (f : Fin s → ℕ → ℝ) (hh : 1 ≤ h) (ha : ∀ j, h ≤ a j) :
    (∑ r ∈ Fintype.piFinset (fun j => Icc (a j + 1 - h) (a j)),
      ∏ j, (f j (r j - 1) - f j (r j))) =
    ∑ E ∈ (univ : Finset (Fin s)).powerset,
      (-1 : ℝ) ^ E.card * ∏ j, f j (corner h a E j) := by
  have telesc (j : Fin s) :
      ∑ i ∈ Icc (a j + 1 - h) (a j), (f j (i - 1) - f j i) =
        f j (a j - h) - f j (a j) := by
    have := ha j
    have hs := sum_Icc_sub (m := a j + 1 - h) (n := a j) (by omega)
      (fun i => -f j (i - 1))
    simpa only [Nat.add_sub_cancel, neg_sub_neg,
      show a j + 1 - h - 1 = a j - h by omega] using hs
  rw [← prod_univ_sum _ (fun j i => f j (i - 1) - f j i)]
  simp_rw [telesc]
  rw [prod_sub (fun j => f j (a j - h)) (fun j => f j (a j))]
  refine sum_congr rfl fun E _ => ?_
  rw [mul_assoc, ← prod_sdiff (subset_univ E)]
  congr 1
  refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_) (prod_congr rfl fun j hj => ?_)
  · simp [corner, (mem_sdiff.mp hj).2]
  · simp [corner, hj]

private lemma corner_small (ha : ∀ j, t + 1 ≤ a j) (hs : ∑ j, a j = m + 1)
    {E : Finset (Fin s)} (he : E ≠ univ) :
    ∑ j, corner (t + 1) a E j ≤ m - t := by
  obtain ⟨i, hi⟩ : ∃ i, i ∉ E := by
    by_contra! h
    exact he (eq_univ_of_forall h)
  have hc : ∑ j ∈ univ.erase i, corner (t + 1) a E j ≤ ∑ j ∈ univ.erase i, a j := by
    apply sum_le_sum
    intro j _
    unfold corner
    split <;> omega
  rw [← sum_erase_add _ _ (mem_univ i)] at hs ⊢
  have : corner (t + 1) a E i = a i - (t + 1) := by simp [corner, hi]
  have := ha i
  omega

/-- The indicator that the first n digits vanish. -/
private def probe (c : Fin s → ℕ → Module.Dual F V) (x : V) (j : Fin s) (n : ℕ) : ℝ :=
  if ∀ i ∈ Ico 1 (n + 1), c j i x = 0 then 1 else 0

private lemma probe_diff (x : V) (j : Fin s) {r : ℕ} (hr : 1 ≤ r) :
    probe c x j (r - 1) - probe c x j r =
      if (∀ i ∈ Ico 1 r, c j i x = 0) ∧ c j r x ≠ 0 then (1 : ℝ) else 0 := by
  have he : (∀ i ∈ Ico 1 (r + 1), c j i x = 0) ↔
      (∀ i ∈ Ico 1 r, c j i x = 0) ∧ c j r x = 0 := by
    simp only [mem_Ico]
    constructor
    · exact fun h => ⟨fun i hi => h i (by omega), h r (by omega)⟩
    · rintro ⟨h, h'⟩ i hi
      by_cases hri : i = r
      · rwa [hri]
      · exact h i (by omega)
  unfold probe
  rw [Nat.sub_add_cancel hr, he]
  by_cases h : c j r x = 0 <;> simp [h]

private def mass (q : ℕ) (_j : Fin s) (n : ℕ) : ℝ := 1 / (q : ℝ)^n

private lemma mass_diff (hq : 2 ≤ q) (j : Fin s) {r : ℕ} (hr : 1 ≤ r) :
    mass q j (r - 1) - mass q j r = ((q : ℝ) - 1) / (q : ℝ)^r := by
  obtain _ | r := r
  · omega
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold mass
  rw [Nat.succ_sub_one, pow_succ]
  field_simp

variable [Fintype V]

private lemma firstError_diff (hq : 2 ≤ q) (r : Fin s → ℕ) (hr : ∀ j, 1 ≤ r j) :
    firstError m c q r =
      (∑ x : V, ∏ j, (probe c x j (r j - 1) - probe c x j (r j))) -
        (q : ℝ)^m * ∏ j, (mass q j (r j - 1) - mass q j (r j)) := by
  have hx (x : V) : (∏ j, (probe c x j (r j - 1) - probe c x j (r j))) =
      if detected c r x then (1 : ℝ) else 0 := by
    simp_rw [probe_diff _ _ (hr _)]
    rw [Fintype.prod_ite_zero
      (p := fun j => (∀ i ∈ Ico 1 (r j), c j i x = 0) ∧ c j (r j) x ≠ 0)
      (f := fun _ => (1 : ℝ)), prod_const_one]
    congr 1
  simp_rw [hx, mass_diff hq _ (hr _)]
  rw [sum_boole, prod_div_distrib, prod_pow_eq_pow_sum, prod_const, card_univ,
    Fintype.card_fin, firstError, mul_div_assoc]

private def prefixError (m : ℕ) (c : Fin s → ℕ → Module.Dual F V)
    (q : ℕ) (a : Fin s → ℕ) : ℝ :=
  (∑ x : V, ∏ j, probe c x j (a j)) - (q : ℝ)^m * ∏ j, mass q j (a j)

private lemma differences (hq : 2 ≤ q) (hh : 1 ≤ h) (ha : ∀ j, h ≤ a j) :
    (∑ r ∈ Fintype.piFinset (fun j => Icc (a j + 1 - h) (a j)), firstError m c q r) =
    ∑ E ∈ (univ : Finset (Fin s)).powerset,
      (-1 : ℝ)^E.card * prefixError m c q (corner h a E) := by
  let R := Fintype.piFinset (fun j => Icc (a j + 1 - h) (a j))
  calc
    _ = ∑ r ∈ R, ((∑ x : V, ∏ j, (probe c x j (r j - 1) - probe c x j (r j))) -
        (q : ℝ)^m * ∏ j, (mass q j (r j - 1) - mass q j (r j))) := by
      refine sum_congr rfl fun r hr => firstError_diff hq r fun j => ?_
      have := ha j
      have := (mem_Icc.mp (Fintype.mem_piFinset.mp hr j)).1
      omega
    _ = _ := by
      unfold R
      rw [sum_sub_distrib, sum_comm, ← mul_sum, expand (mass q) hh ha]
      simp_rw [fun x => expand (probe c x) hh ha]
      rw [sum_comm, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun E _ => ?_
      rw [← mul_sum, prefixError, mul_sub, mul_left_comm ((q : ℝ)^m)]

private lemma mass_prod (a : Fin s → ℕ) :
    (q : ℝ)^m * ∏ j, mass q j (a j) = (q : ℝ)^m / (q : ℝ)^(∑ j, a j) := by
  unfold mass
  rw [prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum, ← mul_div_assoc, mul_one]

omit [Fintype V] in
private lemma probe_prod (a : Fin s → ℕ) (x : V) :
    (∏ j, probe c x j (a j)) =
      if ∀ p : (j : Fin s) × Fin (a j), c p.1 (p.2.val + 1) x = 0 then (1 : ℝ) else 0 := by
  unfold probe
  rw [Fintype.prod_ite_zero (p := fun j => ∀ i ∈ Ico 1 (a j + 1), c j i x = 0)
    (f := fun _ => (1 : ℝ)), prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h p
    exact h p.1 _ (mem_Ico.mpr ⟨by omega, by omega⟩)
  · intro h j i hi
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
    simpa [Nat.sub_add_cancel h₁] using h ⟨j, ⟨i - 1, by omega⟩⟩

/-- Independence partitions the sample space into equally sized fibers. -/
private lemma uniform [Fintype F] {ι : Type} [Fintype ι] {u : ι → Module.Dual F V}
    (hu : LinearIndependent F u) :
    Fintype.card V = Fintype.card F ^ Fintype.card ι * (fiber u 0).card := by
  let digits (x : V) (i : ι) := u i x
  have he (d : ι → F) : (univ.filter fun x => digits x = d).card = (fiber u 0).card := by
    rw [← fiber_card_eq hu d 0]
    congr 1
    ext x
    simp [digits, funext_iff]
  have hr := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := digits)
    (fun x _ => mem_univ (digits x))
  simpa only [he, sum_const, card_univ, smul_eq_mul, Fintype.card_fun] using hr

private lemma prefix_zero [Fintype F] (hp : PrefixIndependent F c m t) (hq : 2 ≤ q)
    (hf : Fintype.card F = q) (hv : Fintype.card V = q^m) (ha : ∑ j, a j ≤ m - t) :
    prefixError m c q a = 0 := by
  let u (p : (j : Fin s) × Fin (a j)) := c p.1 (p.2.val + 1)
  have hu : LinearIndependent F u := hp a ha
  have hc := uniform hu
  rw [hv, hf, Fintype.card_sigma] at hc
  simp only [Fintype.card_fin] at hc
  have hs : (∑ x : V, ∏ j, probe c x j (a j)) = ((fiber u 0).card : ℝ) := by
    simp_rw [probe_prod]
    rw [sum_boole]
    congr 2
    ext x
    simp [u]
  unfold prefixError
  rw [hs, mass_prod, sub_eq_zero, eq_div_iff (by positivity)]
  rw [mul_comm]
  exact_mod_cast hc.symm

private lemma prefix_large (hq : 2 ≤ q) (hs : ∑ j, a j = m + 1) :
    1 / 2 ≤ prefixError m c q a := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hcount : 1 ≤ ∑ x : V, ∏ j, probe c x j (a j) := by
    simp_rw [probe_prod]
    rw [sum_boole, Nat.one_le_cast]
    exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, fun _ => map_zero _⟩⟩
  have hex : (q : ℝ)^m / (q : ℝ)^(m + 1) ≤ 1 / 2 := by
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hq' (pow_pos hq₀ m).le]
  rw [prefixError, mass_prod, hs]
  linarith only [hcount, hex]

end Sign

open Sign in
/-- At the critical total length all proper corners give independent prefixes.
Only the full corner survives, with sign determined by the dimension. -/
theorem firstError_sign [Fintype F] [Fintype V] (hp : PrefixIndependent F c m t)
    (hf : Fintype.card F = q) (hv : Fintype.card V = q^m) (hq : 2 ≤ q)
    (hh : h = t + 1) (ha : ∀ j, h ≤ a j) (hs : ∑ j, a j = m + 1) :
    1 / 2 ≤ (-1 : ℝ)^s *
      ∑ r ∈ Fintype.piFinset (fun j => Icc (a j + 1 - h) (a j)), firstError m c q r := by
  subst h
  rw [differences hq (by omega) ha, sum_eq_single_of_mem univ (mem_powerset.mpr (subset_refl _))]
  · have he : corner (t + 1) a univ = a := by ext j; simp [corner]
    rw [he, card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow,
      one_mul]
    exact prefix_large hq hs
  · intro E _ hne
    rw [prefix_zero hp hq hf hv (corner_small ha hs hne), mul_zero]

end
end KiwiLean.P15c
