module

public import KiwiLean.R401.ColexBlocks
public import Mathlib.Data.Multiset.Sort

@[expose] public section

/-!
# R401 §5: the old-variable shadows in the lower realization

In the form (11), the old-variable monomial under each fresh tag is
y^(i−1) T. This operation leaves every shadow of degree at most D
unchanged for a colex prefix. We also record the full equivalence of
our sorted factor-list monomials and their finite exponent vectors.
-/

namespace KiwiLean.R401.ColexRealizationShadow

open scoped BigOperators
open ColexShadow Monomial

noncomputable section

variable {v r D k : ℕ}

theorem largestFactors_padding (rD : r ≤ D) (Dk : D ≤ k) (w : Monomial v D) :
    largestFactors (rD.trans Dk) (padLeast Dk w) = largestFactors rD w := by
  apply Monomial.ext
  intro i
  rw [factor_largestFactors, factor_largestFactors, padLeast]
  exact factor_pad_below Dk w 0 _ (Fin.castLE (rD.trans Dk) i) (i.isLt.trans_le rD)

/-- Adding copies of the least variable to each prefix term leaves
exactly the same collection of r-divisors for r≤D. -/
theorem shadow_map_padLeast (rD : r ≤ D) (Dk : D ≤ k)
    {A : Set (Monomial v D)} (lower : IsLowerSet A) :
    lowerShadow r (padLeast Dk '' A) = lowerShadow r A := by
  ext p
  constructor
  · rintro ⟨b,⟨w,hw,rfl⟩,pd⟩
    have bound := le_largestFactors_of_factorDivides (rD.trans Dk) pd
    rw [largestFactors_padding rD Dk] at bound
    exact (mem_lowerShadow_iff_padLeast_mem rD lower p).mpr
      (lower ((padLeast_le_iff rD).mpr bound) hw)
  · rintro ⟨w,hw,pd⟩
    refine ⟨padLeast Dk w,⟨w,hw,rfl⟩,?_⟩
    obtain ⟨inc,hincr,same⟩ := pd
    refine ⟨fun i => Fin.castLE Dk (inc i), hincr, ?_⟩
    intro i
    exact (same i).trans (factor_pad_below Dk w 0 _ (Fin.castLE Dk (inc i)) (inc i).isLt).symm

/-- The finite witness sets themselves agree, not just their sizes. -/
theorem shadow_finset_image_padLeast (rD : r ≤ D) (Dk : D ≤ k)
    {A : Finset (Monomial v D)} (lower : IsLowerSet (A : Set (Monomial v D))) :
    lowerShadowFinset r (A.image (padLeast Dk)) = lowerShadowFinset r A := by
  classical
  ext p
  rw [mem_lowerShadowFinset, mem_lowerShadowFinset, Finset.coe_image, shadow_map_padLeast rD Dk lower]

/-- The exponent of a variable is also its sum of occurrence indicators. -/
theorem exponent_eq_sum (w : Monomial v k) (a : Fin (v+1)) :
    w.exponent a = ∑ i, if w.factor i = a then (1 : ℕ) else 0 :=
  Finset.card_filter (fun i => w.factor i = a) _

theorem sum_exponent (w : Monomial v k) : ∑ a, w.exponent a = k := by
  classical
  simp_rw [exponent_eq_sum]
  rw [Finset.sum_comm]
  simp

/-- Padding literally adds the stated exponent of y and no others. -/
theorem exponent_padLeast (w : Monomial v D) (s : ℕ) (a : Fin (v+1)) :
    (padLeast (Nat.le_add_right D s) w).exponent a =
      w.exponent a + (if a=0 then s else 0) := by
  classical
  rw [exponent_eq_sum, exponent_eq_sum, Fin.sum_univ_add]
  have below (i : Fin D) :
      (padLeast (Nat.le_add_right D s) w).factor (Fin.castAdd s i) = w.factor i := by
    exact factor_pad_below _ w 0 _ (Fin.castAdd s i) i.isLt
  have above (i : Fin s) :
      (padLeast (Nat.le_add_right D s) w).factor (Fin.natAdd D i) = 0 := by
    rw [padLeast, factor_pad_above _ _ _ _ _ (Nat.le_add_right D i.val)]
  simp only [below, above]
  by_cases az : a = 0
  · subst a
    simp
  · simp [az, Ne.symm az]

/-- A finite exponent vector of a prescribed homogeneous degree. -/
abbrev Exponent (α : Type*) [Fintype α] (k : ℕ) :=
  {a : α → ℕ // (∑ x, a x) = k}

instance {α : Type*} [Fintype α] (k : ℕ) : Finite (Exponent α k) := by
  classical
  let f (a : Exponent α k) (j : α) : Fin (k+1) :=
    ⟨a.val j, by
      have bound : a.val j ≤ ∑ x, a.val x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [a.property] at bound
      exact Nat.lt_succ_of_le bound⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (funext (fun j => congrArg Fin.val (congrFun h j))))

instance {α : Type*} [Fintype α] (k : ℕ) : Fintype (Exponent α k) := Fintype.ofFinite _

/-- Record the finite exponent vector of the ordered factor tuple. -/
def exponents (w : Monomial v k) : Exponent (Fin (v+1)) k := ⟨w.exponent, sum_exponent w⟩

theorem exponents_injective : Function.Injective (exponents (v:=v) (k:=k)) := by
  intro a b h
  exact eq_of_exponents_eq (congrArg Subtype.val h)


private theorem count_factors {n : ℕ} (f : Fin n → Fin (v+1)) (x : Fin (v+1)) :
    (List.ofFn f).count x = (Finset.univ.filter (fun j => f j = x)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih]
    simp only [Finset.card_filter, Fin.sum_univ_succ, beq_iff_eq, add_comm]

private theorem count_factor_list (w : Monomial v k) (x : Fin (v+1)) :
    (List.ofFn w.factor).count x = w.exponent x := count_factors w.factor x

/-- Recover a factor tuple by sorting exactly the specified copies
of each variable. No bound on an individual exponent is added. -/
theorem exponents_surjective : Function.Surjective (exponents (v:=v) (k:=k)) := by
  classical
  intro a
  let bag := ∑ x : Fin (v+1), Multiset.replicate (a.val x) x
  let sorted := bag.sort (· ≥ ·)
  have length : sorted.length = k := by
    rw [Multiset.length_sort, Multiset.card_sum]
    simpa only [Multiset.card_replicate] using a.property
  let w : Monomial v k :=
    ⟨toLex (fun i => sorted.get (Fin.cast length.symm i)), by
      intro i j h
      exact (Multiset.pairwise_sort bag (· ≥ ·)).rel_get_of_le h⟩
  have listed : List.ofFn w.factor = sorted := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using length.symm
    · intro n hn _
      rw [List.getElem_ofFn]
      rfl
  refine ⟨w,Subtype.ext (funext (fun x => ?_))⟩
  change w.exponent x = a.val x
  rw [← count_factor_list, listed, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Exact identification of the colex monomials with ordinary
homogeneous exponent vectors. -/
def exponentEquiv (v k : ℕ) : Monomial v k ≃ Exponent (Fin (v+1)) k :=
  Equiv.ofBijective exponents ⟨exponents_injective, exponents_surjective⟩

end

end KiwiLean.R401.ColexRealizationShadow
