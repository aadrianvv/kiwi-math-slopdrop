import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Wave 1.1: absolute coefficient bound for truncated toric recurrences.
The rank-prefix count is isolated so the same bound applies to dual intervals. -/
namespace KiwiLean.Wave1_1Toric

open scoped BigOperators

/-- If a truncated recursion combines only smaller ranks with bounded
convolution kernels, and lower flags extend at each fixed rank, then each
coefficient grows at most exponentially in rank times the flag count. -/
theorem coefficient_bound {F : Type*} (rank : F → ℕ) (below : F → Finset F)
    (weight : F → ℝ) (g : F → ℕ → ℝ) (kernel : F → F → ℕ → ℝ)
    (N : ℕ) (K A : ℝ)
    (hrank : ∀ x, rank x ≤ N)
    (hbelow : ∀ x y, y ∈ below x → rank y < rank x)
    (hweight : ∀ x, 0 ≤ weight x)
    (hprefix : ∀ x, ∑ y ∈ below x, weight y ≤ (rank x : ℝ) * weight x)
    (hkernel : ∀ x y j, |kernel x y j| ≤ K)
    (hK : 0 ≤ K) (hA : 1 ≤ A)
    (hbaseA : ((N : ℝ) + 1) * K * N ≤ A)
    (hbase : ∀ x, rank x = 0 → ∀ j, |g x j| ≤ weight x)
    (hvanish : ∀ x j, 0 < rank x → ¬ 2 * j < rank x → g x j = 0)
    (hrec : ∀ x j, 0 < rank x → 2 * j < rank x →
      g x j = -(∑ y ∈ below x, ∑ i ∈ Finset.range (j + 1),
        g y i * kernel x y (j - i))) :
    ∀ x j, |g x j| ≤ A ^ rank x * weight x := by
  have hAp : 0 ≤ A := by linarith
  have main (r : ℕ) : ∀ x, rank x = r → ∀ j, |g x j| ≤ A ^ r * weight x := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro x hx j
      by_cases hz : r = 0
      · simpa [hz] using hbase x (hx.trans hz) j
      have hr : 0 < r := Nat.pos_of_ne_zero hz
      by_cases hj : 2 * j < r
      · let P := A ^ (r - 1)
        have hP : 0 ≤ P := pow_nonneg hAp _
        have hrows (y) (hy : y ∈ below x) (i : ℕ) :
            |g y i * kernel x y (j - i)| ≤ P * weight y * K := by
          have hlt : rank y < r := hx ▸ hbelow x y hy
          have hpow : A ^ rank y ≤ P := by
            dsimp [P]
            exact pow_le_pow_right₀ hA (by omega)
          have hh := (ih _ hlt y rfl i).trans
            (mul_le_mul_of_nonneg_right hpow (hweight y))
          rw [abs_mul]
          exact mul_le_mul hh (hkernel x y _) (abs_nonneg _)
            (mul_nonneg hP (hweight y))
        have hn : r ≤ N := hx ▸ hrank x
        have hNr : (r : ℝ) ≤ N := by exact_mod_cast hn
        have hNr0 : (0 : ℝ) ≤ r := by positivity
        have hjN : (j : ℝ) ≤ N := by exact_mod_cast (show j ≤ N by omega)
        rw [hrec x j (hx ▸ hr) (hx ▸ hj), abs_neg]
        calc
          |∑ y ∈ below x, ∑ i ∈ Finset.range (j + 1),
              g y i * kernel x y (j - i)| ≤
            ∑ y ∈ below x, ∑ i ∈ Finset.range (j + 1),
              |g y i * kernel x y (j - i)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ y ∈ below x, ∑ _i ∈ Finset.range (j + 1), P * weight y * K :=
            Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun i _ => hrows y hy i
          _ = (((j : ℝ) + 1) * K * P) * ∑ y ∈ below x, weight y := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            simp [nsmul_eq_mul]; ring
          _ ≤ (((j : ℝ) + 1) * K * P) * ((r : ℝ) * weight x) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa only [hx] using hprefix x
          _ = (((j : ℝ) + 1) * K * r) * P * weight x := by ring
          _ ≤ A * P * weight x := by
            apply mul_le_mul_of_nonneg_right _ (hweight x)
            apply mul_le_mul_of_nonneg_right _ hP
            refine le_trans ?_ hbaseA
            have hh : ((j : ℝ) + 1) * K ≤ ((N : ℝ) + 1) * K :=
              mul_le_mul_of_nonneg_right (by linarith) hK
            exact mul_le_mul hh hNr hNr0 (by positivity)
          _ = A ^ r * weight x := by
            congr 1
            dsimp [P]
            calc
              A * A ^ (r - 1) = A ^ ((r - 1) + 1) := (pow_succ' _ _).symm
              _ = A ^ r := by congr 1; omega
      · rw [hvanish x j (hx ▸ hr) (hx ▸ hj), abs_zero]
        exact mul_nonneg (pow_nonneg hAp _) (hweight x)
  intro x j
  exact main _ x rfl j

/-- The coefficient of `t^j` in `(t-1)^m`. -/
def binomialKernel (m j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)

/-- The lower-half coefficients in the defining toric g recursion:
isolate the top summand of the reciprocal identity, whose lower half is zero. -/
noncomputable def toricCoeff {F : Type*} (rank : F → ℕ) (below : F → Finset F)
    (hbelow : ∀ x y, y ∈ below x → rank y < rank x) (x : F) (j : ℕ) : ℝ :=
  if rank x = 0 then (if j = 0 then 1 else 0)
  else if 2 * j < rank x then
    -(∑ y ∈ (below x).attach, ∑ i ∈ Finset.range (j + 1),
      toricCoeff rank below hbelow y.val i * binomialKernel (rank x - rank y.val) (j - i))
  else 0
termination_by rank x
decreasing_by exact hbelow x y.val y.property

theorem toricCoeff_le_flags {F : Type*} (rank : F → ℕ) (below : F → Finset F)
    (weight : F → ℝ) (N : ℕ)
    (hbelow : ∀ x y, y ∈ below x → rank y < rank x)
    (hrank : ∀ x, rank x ≤ N)
    (hweight : ∀ x, 0 ≤ weight x)
    (hzero : ∀ x, rank x = 0 → 1 ≤ weight x)
    (hprefix : ∀ x, ∑ y ∈ below x, weight y ≤ (rank x : ℝ) * weight x)
    (x : F) (j : ℕ) :
    |toricCoeff rank below hbelow x j| ≤
      (1 + ((N : ℝ) + 1) * 2 ^ N * N) ^ rank x * weight x := by
  refine coefficient_bound rank below weight _ (fun x y => binomialKernel (rank x - rank y))
    N (2 ^ N) (1 + ((N : ℝ) + 1) * 2 ^ N * N) hrank hbelow hweight hprefix
      ?_ (by positivity) (le_add_of_nonneg_right (by positivity))
    ?_ ?_ ?_ ?_ x j
  · intro a _ k
    unfold binomialKernel
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    rename_i b
    have hc : ((rank a - rank b).choose k : ℝ) ≤ 2 ^ (rank a - rank b) := by
      exact_mod_cast Nat.choose_le_two_pow (rank a - rank b) k
    exact hc.trans (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans (hrank a)))
  · linarith
  · intro a ha k
    rw [toricCoeff]
    simp only [ha, ite_true]
    split <;> simp [hweight, hzero a ha]
  · intro a k ha hk
    rw [toricCoeff, ite_eq_right ha.ne', ite_eq_right hk]
  · intro a k ha hk
    rw [toricCoeff, ite_eq_right ha.ne', ite_eq_left hk]
    congr 1
    exact Finset.sum_attach (f := fun y => ∑ i ∈ Finset.range (k + 1),
      toricCoeff rank below hbelow y i * binomialKernel (rank a - rank y) (k - i)) _

/-- Keeping the top at its own layer lets every proper prefix extend to
a saturated chain, expressed here by the predecessor cover property. -/
theorem rank_layer_bound {F : Type*} [DecidableEq F]
    (rank : F → ℕ) (below pred : F → Finset F) (w : F → ℝ)
    (hbelow : ∀ x y, y ∈ below x → rank y < rank x)
    (hp : ∀ x y, y ∈ pred x → rank y < rank x)
    (hcover : ∀ x y, y ∈ below x → ∃ z ∈ pred x, y ∈ insert z (below z))
    (hw : ∀ x, 0 ≤ w x)
    (hcount : ∀ x, 0 < rank x → w x = ∑ z ∈ pred x, w z) :
    ∀ x k, ∑ y ∈ (insert x (below x)).filter (fun y => rank y = k), w y ≤ w x := by
  let layer (x : F) (k : ℕ) := (insert x (below x)).filter (fun y => rank y = k)
  change ∀ x k, ∑ y ∈ layer x k, w y ≤ w x
  have main (r : ℕ) : ∀ x, rank x = r → ∀ k, ∑ y ∈ layer x k, w y ≤ w x := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro x hx k
      rcases lt_trichotomy k r with hk | hk | hk
      · have cover (y) (hy : y ∈ layer x k) : ∃ z ∈ pred x, y ∈ layer z k := by
          have hyl := Finset.mem_filter.mp hy
          have hyx : y ≠ x := by
            intro eq
            rw [eq, hx] at hyl
            exact hk.ne hyl.2.symm
          obtain ⟨z, hz, hyz⟩ := hcover x y ((Finset.mem_insert.mp hyl.1).resolve_left hyx)
          exact ⟨z, hz, Finset.mem_filter.mpr ⟨hyz, hyl.2⟩⟩
        calc
          ∑ y ∈ layer x k, w y ≤
              ∑ y ∈ layer x k, ∑ z ∈ pred x, if y ∈ layer z k then w y else 0 := by
            apply Finset.sum_le_sum
            intro y hy
            obtain ⟨z, hz, hz'⟩ := cover y hy
            have hh := Finset.single_le_sum (f := fun z => if y ∈ layer z k then w y else 0)
              (fun z _ => by split <;> simp [hw]) hz
            simpa [hz'] using hh
          _ = ∑ z ∈ pred x, ∑ y ∈ layer x k, if y ∈ layer z k then w y else 0 :=
            Finset.sum_comm
          _ ≤ ∑ z ∈ pred x, w z := by
            apply Finset.sum_le_sum
            intro z hz
            rw [← Finset.sum_filter]
            refine (Finset.sum_le_sum_of_subset_of_nonneg (t := layer z k) ?_ (fun y _ _ => hw y)).trans ?_
            · intro y hy
              exact (Finset.mem_filter.mp hy).2
            · exact ih (rank z) (hx ▸ hp x z hz) z rfl k
          _ = w x := (hcount x (hx ▸ (by omega))).symm
      · have heq : layer x k = {x} := by
          ext y
          simp only [layer, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hy | hy, hy'⟩
            · exact hy
            · have hlt := hbelow x y hy
              omega
          · rintro rfl
            exact ⟨Or.inl rfl, hx.trans hk.symm⟩
        simp [heq]
      · have hempty : layer x k = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
          rcases Finset.mem_insert.mp hy with hy | hy
          · rw [hy, hx] at hy'
            omega
          · have hlt := hbelow x y hy
            omega
        simpa [hempty] using hw x
  exact fun x k => main (rank x) x rfl k

/-- A direct absolute bound on the toric coefficients with flag-count
weights split by the ranks of proper prefixes. -/
theorem toricCoeff_le_recursive_flags {F : Type*} [DecidableEq F]
    (rank : F → ℕ) (below pred : F → Finset F) (w : F → ℝ) (N : ℕ)
    (hbelow : ∀ x y, y ∈ below x → rank y < rank x)
    (hp : ∀ x y, y ∈ pred x → rank y < rank x)
    (hcover : ∀ x y, y ∈ below x → ∃ z ∈ pred x, y ∈ insert z (below z))
    (hrank : ∀ x, rank x ≤ N)
    (hw : ∀ x, 0 ≤ w x)
    (hzero : ∀ x, rank x = 0 → 1 ≤ w x)
    (hcount : ∀ x, 0 < rank x → w x = ∑ z ∈ pred x, w z)
    (x : F) (j : ℕ) :
    |toricCoeff rank below hbelow x j| ≤
      (1 + ((N : ℝ) + 1) * 2 ^ N * N) ^ rank x * w x := by
  apply toricCoeff_le_flags rank below w N hbelow hrank hw hzero _ x j
  intro u
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := below u) (t := Finset.range (rank u)) (g := rank)
    (fun y hy => Finset.mem_range.mpr (hbelow u y hy)) w]
  calc
    _ ≤ ∑ _k ∈ Finset.range (rank u), w u := by
      apply Finset.sum_le_sum
      intro k _
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (t := (insert u (below u)).filter (fun y => rank y = k)) ?_
        (fun y _ _ => hw y)).trans ?_
      · intro y hy
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem h₁, h₂⟩
      · exact rank_layer_bound rank below pred w hbelow hp hcover hw hcount u k
    _ = _ := by simp [nsmul_eq_mul]

/-- The constant term is 1 on Eulerian intervals, from their alternating
rank sum. This is the constant-term input for the signed local h* formula. -/
theorem toricCoeff_zero_of_eulerian {F : Type*}
    (rank : F → ℕ) (below : F → Finset F)
    (hbelow : ∀ x y, y ∈ below x → rank y < rank x)
    (he : ∀ x, 0 < rank x →
      ∑ y ∈ below x, (-1 : ℝ) ^ (rank x - rank y) = -1) (x : F) :
    toricCoeff rank below hbelow x 0 = 1 := by
  have main (r : ℕ) : ∀ x, rank x = r → toricCoeff rank below hbelow x 0 = 1 := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro x hx
      by_cases h : rank x = 0
      · rw [toricCoeff]
        simp [h]
      have hpos : 0 < rank x := Nat.pos_of_ne_zero h
      rw [toricCoeff, ite_eq_right h, ite_eq_left (by simpa using hpos)]
      have hs : (∑ y ∈ (below x).attach, ∑ i ∈ Finset.range (0 + 1),
          toricCoeff rank below hbelow y.val i * binomialKernel (rank x - rank y.val) (0 - i)) =
          ∑ y ∈ below x, (-1 : ℝ) ^ (rank x - rank y) := by
        calc
          _ = ∑ y ∈ (below x).attach, (-1 : ℝ) ^ (rank x - rank y.val) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hy := ih (rank y.val) (hx ▸ hbelow x y.val y.property) y.val rfl
            simp [hy, binomialKernel]
          _ = _ := Finset.sum_attach (f := fun y => (-1 : ℝ) ^ (rank x - rank y)) _
      rw [hs, he x hpos]
      norm_num
  exact main _ x rfl

end KiwiLean.Wave1_1Toric


