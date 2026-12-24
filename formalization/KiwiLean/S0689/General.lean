module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0689.General

noncomputable section

def weightedSum (p : ℕ → ℤ) (c : ℕ →₀ ℤ) : ℤ :=
  c.sum fun i x => x * p i

def representationCost (a : ℕ → ℝ) (c : ℕ →₀ ℤ) : ℝ :=
  c.sum fun i x => a i * |x|

def norm (p : ℕ → ℤ) (a : ℕ → ℝ) (x : ℤ) : ℝ :=
  sInf {r : ℝ | ∃ c : ℕ →₀ ℤ, weightedSum p c = x ∧ representationCost a c = r}

def lowerBound (a : ℕ → ℝ) (M : ℝ) : ℝ := min (a 0) (1 / (2 * M))

theorem representationCost_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ℕ →₀ ℤ) :
    0 ≤ representationCost a c := by
  apply Finsupp.sum_nonneg'
  intro i
  apply mul_nonneg (ha i)
  exact_mod_cast (abs_nonneg (c i))

theorem weightedSum_single_zero {p : ℕ → ℤ} (hp0 : p 0 = 1) (x : ℤ) :
    weightedSum p (Finsupp.single 0 x) = x := by
  simp [weightedSum, hp0]

theorem weightedSum_sub (p : ℕ → ℤ) (c d : ℕ →₀ ℤ) :
    weightedSum p (c - d) = weightedSum p c - weightedSum p d := by
  unfold weightedSum
  apply Finsupp.sum_sub_index
  intro i b₁ b₂
  simp [sub_mul]

theorem norm_le_of_weightedSum {p : ℕ → ℤ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    {x : ℤ} {c : ℕ →₀ ℤ} (hc : weightedSum p c = x) : norm p a x ≤ representationCost a c := by
  unfold norm
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨d, _, rfl⟩
    exact representationCost_nonneg ha d
  · exact ⟨c, hc, rfl⟩

theorem norm_nonneg {p : ℕ → ℤ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hp0 : p 0 = 1) (x : ℤ) :
    0 ≤ norm p a x := by
  unfold norm
  apply le_csInf
  · exact ⟨representationCost a (Finsupp.single 0 x), Finsupp.single 0 x,
      weightedSum_single_zero hp0 x, rfl⟩
  · rintro r ⟨c, _, rfl⟩
    exact representationCost_nonneg ha c

theorem representationCost_eq_sum_real (a : ℕ → ℝ) (c : ℕ →₀ ℤ) :
    representationCost a c = ∑ i ∈ c.support, a i * |(c i : ℝ)| := by
  unfold representationCost Finsupp.sum
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  rfl

theorem weightedSum_eq_add_erase (p : ℕ → ℤ) (c : ℕ →₀ ℤ) {i : ℕ} (hi : i ∈ c.support) :
    weightedSum p c = (∑ j ∈ c.support.erase i, c j * p j) + c i * p i := by
  unfold weightedSum Finsupp.sum
  rw [← Finset.sum_erase_add _ _ hi]

theorem representationCost_eq_add_erase (a : ℕ → ℝ) (c : ℕ →₀ ℤ) {i : ℕ}
    (hi : i ∈ c.support) :
    representationCost a c =
      (∑ j ∈ c.support.erase i, a j * |(c j : ℝ)|) + a i * |(c i : ℝ)| := by
  rw [representationCost_eq_sum_real]
  exact (Finset.sum_erase_add _ _ hi).symm

theorem abs_sum_le_mul_cost {p : ℕ → ℤ} {a : ℕ → ℝ} {M : ℝ} {i : ℕ}
    (hppos : ∀ j, 0 < p j)
    (hratio : ∀ j < i, (p j : ℝ) ≤ M * a j * (p i : ℝ))
    (s : Finset ℕ) (hs : ∀ j ∈ s, j < i) (c : ℕ → ℤ) :
    |∑ j ∈ s, (c j : ℝ) * (p j : ℝ)| ≤
      (M * (p i : ℝ)) * (∑ j ∈ s, a j * |(c j : ℝ)|) := by
  calc
    |∑ j ∈ s, (c j : ℝ) * (p j : ℝ)| ≤
        ∑ j ∈ s, |(c j : ℝ) * (p j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, (a j * |(c j : ℝ)|) * (M * (p i : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ p j by exact_mod_cast (hppos j).le)]
      calc
        |(c j : ℝ)| * (p j : ℝ) ≤ |(c j : ℝ)| * (M * a j * (p i : ℝ)) :=
          mul_le_mul_of_nonneg_left (hratio j (hs j hj)) (abs_nonneg _)
        _ = (a j * |(c j : ℝ)|) * (M * (p i : ℝ)) := by ring
    _ = (M * (p i : ℝ)) * (∑ j ∈ s, a j * |(c j : ℝ)|) := by
      rw [mul_comm (M * (p i : ℝ)), Finset.sum_mul]

theorem pred_sub_one_le_abs {p : ℕ → ℤ} {i : ℕ} {c : ℤ} (hc : c ≠ 0) (hp : 1 ≤ p i) :
    (p i : ℝ) - 1 ≤ |1 - (c : ℝ) * (p i : ℝ)| := by
  have hpR : (1 : ℝ) ≤ p i := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p i := by linarith
  rcases lt_or_gt_of_ne hc with hc | hc
  · have hc0 : (0 : ℝ) ≤ -(c : ℝ) := by exact_mod_cast (show 0 ≤ -c by omega)
    have hc1 : (1 : ℝ) ≤ -(c : ℝ) := by exact_mod_cast (show 1 ≤ -c by omega)
    have hprod : (0 : ℝ) ≤ (-(c : ℝ) - 1) * p i := mul_nonneg (by linarith) hp0
    have hnonneg : (0 : ℝ) ≤ 1 - (c : ℝ) * p i := by
      nlinarith [mul_nonneg hc0 hp0]
    rw [abs_of_nonneg hnonneg]
    nlinarith
  · have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
    have hprod : (0 : ℝ) ≤ ((c : ℝ) - 1) * p i := mul_nonneg (by linarith) hp0
    have hnonpos : 1 - (c : ℝ) * p i ≤ 0 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ c by linarith) hp0]
    rw [abs_of_nonpos hnonpos]
    nlinarith

theorem lowerBound_le_cost_of_max {p : ℕ → ℤ} {a : ℕ → ℝ} {M : ℝ} {c : ℕ →₀ ℤ} {i : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hppos : ∀ j, 0 < p j)
    (ha : ∀ j, 0 < a j) (hM : 0 < M)
    (hratio : ∀ j < i, (p j : ℝ) ≤ M * a j * (p i : ℝ))
    (hi : i ∈ c.support) (hmax : ∀ j ∈ c.support, j ≤ i) (hi1 : 1 ≤ i)
    (hc : weightedSum p c = 1) : lowerBound a M ≤ representationCost a c := by
  let s : Finset ℕ := c.support.erase i
  have hs : ∀ j ∈ s, j < i := by
    intro j hj
    have hne := Finset.ne_of_mem_erase hj
    have hle := hmax j (Finset.mem_of_mem_erase hj)
    omega
  have hsum := weightedSum_eq_add_erase p c hi
  rw [hc] at hsum
  have hsumR : (∑ j ∈ s, (c j : ℝ) * (p j : ℝ)) = 1 - (c i : ℝ) * (p i : ℝ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hsum
    push_cast at hcast
    dsimp [s]
    linarith
  have hpi1 : 1 ≤ p i := (hppos i)
  have hpi2 : 2 ≤ p i := by
    have hlt : p 0 < p i := hp (by omega)
    rw [hp0] at hlt
    omega
  have htop := pred_sub_one_le_abs (p := p) (i := i) (c := c i)
    (Finsupp.mem_support_iff.mp hi) hpi1
  rw [← hsumR] at htop
  have hhalf : (p i : ℝ) / 2 ≤ |∑ j ∈ s, (c j : ℝ) * (p j : ℝ)| := by
    have hpi2R : (2 : ℝ) ≤ p i := by exact_mod_cast hpi2
    linarith
  have hEarlier := abs_sum_le_mul_cost (p := p) (a := a) (M := M) (i := i)
    hppos hratio s hs c
  have hMcost : (p i : ℝ) / 2 ≤ (M * (p i : ℝ)) * (∑ j ∈ s, a j * |(c j : ℝ)|) :=
    hhalf.trans hEarlier
  have hpiR : (0 : ℝ) < p i := by exact_mod_cast hppos i
  have hhalfM : (1 : ℝ) / 2 ≤ M * (∑ j ∈ s, a j * |(c j : ℝ)|) := by
    apply le_of_mul_le_mul_left (a := (p i : ℝ)) _ hpiR
    convert hMcost using 1 <;> ring
  have hcost : 1 / (2 * M) ≤ ∑ j ∈ s, a j * |(c j : ℝ)| := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hM)).mpr
    nlinarith
  rw [representationCost_eq_add_erase a c hi]
  have htopnonneg : 0 ≤ a i * |(c i : ℝ)| :=
    mul_nonneg (ha i).le (abs_nonneg _)
  have hmin : lowerBound a M ≤ 1 / (2 * M) := min_le_right _ _
  dsimp [s] at hcost
  linarith

theorem lowerBound_le_representationCost {p : ℕ → ℤ} {a : ℕ → ℝ} {M : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (ha : ∀ j, 0 < a j) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * a j * (p i : ℝ))
    {c : ℕ →₀ ℤ} (hc : weightedSum p c = 1) : lowerBound a M ≤ representationCost a c := by
  have hppos : ∀ j, 0 < p j := by
    intro j
    have h := hp.monotone (Nat.zero_le j)
    rw [hp0] at h
    omega
  have hsne : c.support.Nonempty := by
    by_contra h
    have hc0 : c = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    subst c
    simp [weightedSum] at hc
  let i : ℕ := c.support.max' hsne
  have hi : i ∈ c.support := Finset.max'_mem _ hsne
  have hmax : ∀ j ∈ c.support, j ≤ i := by
    intro j hj
    exact Finset.le_max' _ j hj
  by_cases hi0 : i = 0
  · rw [hi0] at hi hmax
    have hsupport : c.support = {0} := by
      apply Finset.Subset.antisymm
      · intro j hj
        have hle := hmax j hj
        simp only [Finset.mem_singleton]
        omega
      · exact Finset.singleton_subset_iff.mpr hi
    unfold weightedSum Finsupp.sum at hc
    rw [hsupport] at hc
    simp [hp0] at hc
    rw [representationCost_eq_sum_real, hsupport]
    simp [hc]
    exact min_le_left _ _
  · exact lowerBound_le_cost_of_max (i := i) hp0 hp hppos ha hM
      (fun j hj => hratio j i hj) hi hmax (by omega) hc

theorem lowerBound_le_norm_one {p : ℕ → ℤ} {a : ℕ → ℝ} {M : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (ha : ∀ j, 0 < a j) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * a j * (p i : ℝ)) :
    lowerBound a M ≤ norm p a 1 := by
  unfold norm
  apply le_csInf
  · exact ⟨representationCost a (Finsupp.single 0 1), Finsupp.single 0 1,
      weightedSum_single_zero hp0 1, rfl⟩
  · rintro r ⟨c, hc, rfl⟩
    exact lowerBound_le_representationCost hp0 hp ha hM hratio hc

theorem zero_lt_norm_one {p : ℕ → ℤ} {a : ℕ → ℝ} {M : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (ha : ∀ j, 0 < a j) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * a j * (p i : ℝ)) :
    0 < norm p a 1 := by
  exact (lt_min (ha 0) (by positivity)).trans_le
    (lowerBound_le_norm_one hp0 hp ha hM hratio)

theorem weightedSum_add (p : ℕ → ℤ) (c d : ℕ →₀ ℤ) :
    weightedSum p (c + d) = weightedSum p c + weightedSum p d := by
  unfold weightedSum
  rw [Finsupp.sum_add_index' (fun i ↦ by simp) (fun i a b ↦ by simp [add_mul])]

theorem weightedSum_neg (p : ℕ → ℤ) (c : ℕ →₀ ℤ) :
    weightedSum p (-c) = -weightedSum p c := by
  rw [show -c = 0 - c by simp, weightedSum_sub]
  rw [show weightedSum p 0 = 0 by simp [weightedSum], zero_sub]

theorem representationCost_neg (a : ℕ → ℝ) (c : ℕ →₀ ℤ) :
    representationCost a (-c) = representationCost a c := by
  unfold representationCost
  rw [Finsupp.sum_neg_index (fun i ↦ by simp)]
  apply Finsupp.sum_congr
  intro i _
  rw [abs_neg]

theorem representationCost_add_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (c d : ℕ →₀ ℤ) :
    representationCost a (c + d) ≤ representationCost a c + representationCost a d := by
  classical
  let s : Finset ℕ := c.support ∪ d.support
  have hcs : c.support ⊆ s := Finset.subset_union_left
  have hds : d.support ⊆ s := Finset.subset_union_right
  have hadds : (c + d).support ⊆ s := Finsupp.support_add
  have hcostc : representationCost a c = ∑ i ∈ s, a i * |(c i : ℝ)| := by
    rw [representationCost_eq_sum_real]
    apply Finset.sum_subset hcs
    intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  have hcostd : representationCost a d = ∑ i ∈ s, a i * |(d i : ℝ)| := by
    rw [representationCost_eq_sum_real]
    apply Finset.sum_subset hds
    intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  have hcostadd : representationCost a (c + d) = ∑ i ∈ s, a i * |((c + d) i : ℝ)| := by
    rw [representationCost_eq_sum_real]
    apply Finset.sum_subset hadds
    intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  rw [hcostadd, hcostc, hcostd]
  calc
    ∑ i ∈ s, a i * |((c + d) i : ℝ)| ≤
        ∑ i ∈ s, (a i * |(c i : ℝ)| + a i * |(d i : ℝ)|) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        a i * |((c + d) i : ℝ)| = a i * |(c i : ℝ) + (d i : ℝ)| := by
          rw [Finsupp.add_apply]
          push_cast
          rfl
        _ ≤ a i * (|(c i : ℝ)| + |(d i : ℝ)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (ha i)
        _ = a i * |(c i : ℝ)| + a i * |(d i : ℝ)| := by ring
    _ = (∑ i ∈ s, a i * |(c i : ℝ)|) + ∑ i ∈ s, a i * |(d i : ℝ)| :=
      Finset.sum_add_distrib

theorem norm_zero {p : ℕ → ℤ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp0 : p 0 = 1) : norm p a 0 = 0 := by
  apply le_antisymm
  · simpa [representationCost] using norm_le_of_weightedSum (p := p) (a := a) ha
      (x := 0) (c := 0) (by simp [weightedSum])
  · exact norm_nonneg ha hp0 0

theorem norm_neg {p : ℕ → ℤ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp0 : p 0 = 1) (x : ℤ) : norm p a (-x) = norm p a x := by
  have hforward (z : ℤ) : norm p a (-z) ≤ norm p a z := by
    apply le_csInf
    · exact ⟨representationCost a (Finsupp.single 0 z), Finsupp.single 0 z,
        weightedSum_single_zero hp0 z, rfl⟩
    · rintro r ⟨c, hc, rfl⟩
      rw [← representationCost_neg a c]
      apply norm_le_of_weightedSum ha
      rw [weightedSum_neg, hc]
  apply le_antisymm (hforward x)
  simpa using hforward (-x)

theorem norm_add_le {p : ℕ → ℤ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp0 : p 0 = 1) (x y : ℤ) :
    norm p a (x + y) ≤ norm p a x + norm p a y := by
  have hfull (c d : ℕ →₀ ℤ) (hc : weightedSum p c = x) (hd : weightedSum p d = y) :
      norm p a (x + y) ≤ representationCost a c + representationCost a d := by
    apply (norm_le_of_weightedSum ha (c := c + d) ?_).trans (representationCost_add_le ha c d)
    rw [weightedSum_add, hc, hd]
  have hleft (d : ℕ →₀ ℤ) (hd : weightedSum p d = y) :
      norm p a (x + y) ≤ norm p a x + representationCost a d := by
    have hbound : norm p a (x + y) - representationCost a d ≤ norm p a x := by
      apply le_csInf
      · exact ⟨representationCost a (Finsupp.single 0 x), Finsupp.single 0 x,
          weightedSum_single_zero hp0 x, rfl⟩
      · rintro r ⟨c, hc, rfl⟩
        have h := hfull c d hc hd
        linarith
    linarith
  have hbound : norm p a (x + y) - norm p a x ≤ norm p a y := by
    apply le_csInf
    · exact ⟨representationCost a (Finsupp.single 0 y), Finsupp.single 0 y,
        weightedSum_single_zero hp0 y, rfl⟩
    · rintro r ⟨d, hd, rfl⟩
      have h := hleft d hd
      linarith
  linarith

theorem one_div_M_le_representationCost_of_weightedSum_zero
    {p : ℕ → ℤ} {a : ℕ → ℝ} {M : ℝ} {c : ℕ →₀ ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (ha : ∀ j, 0 < a j) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * a j * (p i : ℝ))
    (hc : c ≠ 0) (hzero : weightedSum p c = 0) :
    1 / M ≤ representationCost a c := by
  have hppos : ∀ j, 0 < p j := by
    intro j
    have h := hp.monotone (Nat.zero_le j)
    rw [hp0] at h
    omega
  have hsne : c.support.Nonempty := by
    by_contra h
    have hc0 : c = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    exact hc hc0
  let i : ℕ := c.support.max' hsne
  have hi : i ∈ c.support := Finset.max'_mem _ hsne
  have hmax : ∀ j ∈ c.support, j ≤ i := by
    intro j hj
    exact Finset.le_max' _ j hj
  let s : Finset ℕ := c.support.erase i
  have hs : ∀ j ∈ s, j < i := by
    intro j hj
    have hne := Finset.ne_of_mem_erase hj
    have hle := hmax j (Finset.mem_of_mem_erase hj)
    omega
  have hsum := weightedSum_eq_add_erase p c hi
  rw [hzero] at hsum
  have hsumR : (∑ j ∈ s, (c j : ℝ) * (p j : ℝ)) = -(c i : ℝ) * (p i : ℝ) := by
    have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) hsum
    push_cast at hcast
    dsimp [s]
    linarith
  have hciZ : 1 ≤ |c i| := by
    have hpos := abs_pos.mpr (Finsupp.mem_support_iff.mp hi)
    omega
  have hci : (1 : ℝ) ≤ |(c i : ℝ)| := by exact_mod_cast hciZ
  have hpiR : (0 : ℝ) < p i := by exact_mod_cast hppos i
  have htop : (p i : ℝ) ≤ |∑ j ∈ s, (c j : ℝ) * (p j : ℝ)| := by
    rw [hsumR, abs_mul, abs_neg, abs_of_nonneg hpiR.le]
    nlinarith
  have hEarlier := abs_sum_le_mul_cost (p := p) (a := a) (M := M) (i := i)
    hppos (fun j hj ↦ hratio j i hj) s hs c
  have hMcost : (p i : ℝ) ≤ (M * (p i : ℝ)) *
      (∑ j ∈ s, a j * |(c j : ℝ)|) := htop.trans hEarlier
  have hMcost' : (1 : ℝ) ≤ M * (∑ j ∈ s, a j * |(c j : ℝ)|) := by
    apply le_of_mul_le_mul_left (a := (p i : ℝ)) _ hpiR
    convert hMcost using 1 <;> ring
  have hcost : 1 / M ≤ ∑ j ∈ s, a j * |(c j : ℝ)| := by
    apply (div_le_iff₀ hM).mpr
    nlinarith
  rw [representationCost_eq_add_erase a c hi]
  have htopnonneg : 0 ≤ a i * |(c i : ℝ)| :=
    mul_nonneg (ha i).le (abs_nonneg _)
  dsimp [s] at hcost
  linarith

theorem one_div_M_le_representationCost_sub_of_relations
    {p : ℕ → ℤ} {a : ℕ → ℝ} {M : ℝ} {c d : ℕ →₀ ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (ha : ∀ j, 0 < a j) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * a j * (p i : ℝ))
    (hc : weightedSum p c = 0) (hd : weightedSum p d = 0) (hcd : c ≠ d) :
    1 / M ≤ representationCost a (c - d) := by
  apply one_div_M_le_representationCost_of_weightedSum_zero hp0 hp ha hM hratio
  · exact sub_ne_zero.mpr hcd
  · rw [weightedSum_sub, hc, hd, sub_self]

end

end KiwiLean.S0689.General
