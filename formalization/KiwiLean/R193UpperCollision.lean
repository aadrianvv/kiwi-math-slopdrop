import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Discrete slicing: collision and extraction in the moderate-volume case

The finite argument in §2 of the R193 proof. Integer evaluation collisions give
short annihilating differences. We count the differences in the already chosen
span separately, including the diagonal, before averaging over surviving points.

The full sample cardinal and the low-rank covering cardinal are explicit inputs.
Nothing here proves the general upper bound or the large-volume case.
-/

open scoped BigOperators
open Finset

namespace KiwiLean.R193UpperCollision

abbrev Grid (n : ℕ) := Fin n → ℤ
abbrev Space (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- The usual embedding of the standard lattice in its real coordinate space. -/
def realGrid (u : Grid n) : Space n := fun i => u i

@[simp] theorem realGrid_zero : realGrid (0 : Grid n) = 0 := by
  ext i
  simp [realGrid]

@[simp] theorem realGrid_sub (u v : Grid n) :
    realGrid (u - v) = realGrid u - realGrid v := by
  ext i
  simp [realGrid]

def intDot (u x : Grid n) : ℤ := ∑ i, u i * x i

theorem intDot_sub_left (u v x : Grid n) :
    intDot (u - v) x = intDot u x - intDot v x := by
  simp only [intDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Evaluation of a real normal on the fixed real point `x`. -/
def evaluation (x : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun := fun u => ∑ i, u i * x i
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_assoc, Finset.mul_sum]

@[simp] theorem evaluation_realGrid (u x : Grid n) :
    evaluation (realGrid x) (realGrid u) = (intDot u x : ℝ) := by
  change (∑ i, (u i : ℝ) * (x i : ℝ)) = ((∑ i, u i * x i : ℤ) : ℝ)
  norm_cast

/-- A lattice normal bounded by `R` in absolute value on every point of `K`.
For a symmetric body and positive `R`, this is the lattice condition for the
dilate `R K°` of the polar. -/
def ShortNormal (K : Set (Space n)) (R : ℝ) (u : Grid n) : Prop :=
  ∀ x ∈ K, |evaluation x (realGrid u)| ≤ R

theorem ShortNormal.sub {K : Set (Space n)} {R : ℝ} {u v : Grid n}
    (hu : ShortNormal K R u) (hv : ShortNormal K R v) :
    ShortNormal K (2 * R) (u - v) := by
  intro x hx
  rw [realGrid_sub, map_sub]
  calc
    _ ≤ |evaluation x (realGrid u)| + |evaluation x (realGrid v)| := abs_sub _ _
    _ ≤ R + R := add_le_add (hu x hx) (hv x hx)
    _ = 2 * R := by ring

/-- Exact collision counting followed by Cauchy–Schwarz. The comparison uses
ordered pairs and includes the diagonal. -/
theorem square_card_le_card_labels_mul_collisions {α β : Type*}
    [DecidableEq β] (S : Finset α) (labels : Finset β) (f : α → β)
    (hf : ∀ u ∈ S, f u ∈ labels) :
    (S.card : ℝ)^2 ≤ (labels.card : ℝ) *
      (((S ×ˢ S).filter fun p => f p.1 = f p.2).card : ℝ) := by
  let pairs := (S ×ˢ S).filter fun p => f p.1 = f p.2
  let c (b : β) := (S.filter fun u => f u = b).card
  have hmass_nat : S.card = ∑ b ∈ labels, c b :=
    Finset.card_eq_sum_card_fiberwise (fun u hu => hf u hu)
  have hmass : (∑ b ∈ labels, (c b : ℝ)) = (S.card : ℝ) := by
    exact_mod_cast hmass_nat.symm
  have hpair_label : Set.MapsTo (fun p : α × α => f p.1) ↑pairs ↑labels := by
    intro p hp
    exact hf p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hpair_nat : pairs.card = ∑ b ∈ labels, (c b)^2 := by
    rw [Finset.card_eq_sum_card_fiberwise hpair_label]
    apply Finset.sum_congr rfl
    intro b hb
    let fiber := S.filter fun u => f u = b
    have hsplit : pairs.filter (fun p => f p.1 = b) = fiber ×ˢ fiber := by
      ext p
      simp only [pairs, fiber, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hleft, hright⟩, heq⟩, hlabel⟩
        exact ⟨⟨hleft, hlabel⟩, ⟨hright, heq.symm.trans hlabel⟩⟩
      · rintro ⟨⟨hleft, hlabel⟩, hright, hother⟩
        exact ⟨⟨⟨hleft, hright⟩, hlabel.trans hother.symm⟩, hlabel⟩
    rw [hsplit, Finset.card_product, pow_two]
  have hpair : (∑ b ∈ labels, (c b : ℝ)^2) = (pairs.card : ℝ) := by
    exact_mod_cast hpair_nat.symm
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hmass, hpair] using
    Finset.sum_mul_sq_le_sq_mul_sq labels (fun _ => (1 : ℝ)) (fun b => (c b : ℝ))

/-- The actual ordered collision pairs of short integer normals at a lattice
point: at most `2⌊R⌋+1 ≤ 3 R` integer evaluation labels. -/
theorem collision_lower_bound (K : Set (Space n)) {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Grid n)) (hS : ∀ u ∈ S, ShortNormal K R u)
    {x : Grid n} (hx : realGrid x ∈ K) :
    (S.card : ℝ)^2 / (3 * R) ≤
      (((S ×ˢ S).filter fun p => intDot p.1 x = intDot p.2 x).card : ℝ) := by
  let a : ℤ := ⌊R⌋
  let labels : Finset ℤ := Icc (-a) a
  have ha : 0 ≤ a := Int.floor_nonneg.mpr (by linarith : 0 ≤ R)
  have hcard : (labels.card : ℝ) ≤ 3 * R := by
    have hnonneg : 0 ≤ a + 1 - -a := by omega
    have hcast : ((a + 1 - -a).toNat : ℤ) = a + 1 - -a :=
      Int.natCast_toNat_eq_self.mpr hnonneg
    have hcastReal : ((a + 1 - -a).toNat : ℝ) = ((a + 1 - -a : ℤ) : ℝ) := by
      exact_mod_cast hcast
    change ((Icc (-a) a).card : ℝ) ≤ 3 * R
    rw [Int.card_Icc, hcastReal]
    push_cast
    change (↑(⌊R⌋ : ℤ) : ℝ) + 1 - -↑(⌊R⌋ : ℤ) ≤ 3 * R
    linarith [Int.floor_le R]
  have hlabel : ∀ u ∈ S, intDot u x ∈ labels := by
    intro u hu
    have hval : |(intDot u x : ℝ)| ≤ R := by simpa using hS u hu _ hx
    obtain ⟨hl, hh⟩ := abs_le.mp hval
    have hupr : intDot u x ≤ a := Int.le_floor.mpr hh
    have hlwr : -intDot u x ≤ a := Int.le_floor.mpr (by simpa only [Int.cast_neg] using neg_le.mp hl)
    exact Finset.mem_Icc.mpr ⟨by omega, hupr⟩
  apply (div_le_iff₀ (by linarith : 0 < 3 * R)).2
  exact (square_card_le_card_labels_mul_collisions S labels (fun u => intDot u x) hlabel).trans
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcard (by positivity :
      0 ≤ (((S ×ˢ S).filter fun p => intDot p.1 x = intDot p.2 x).card : ℝ)))

open scoped Classical

/-- The subspace-membership test is on the integer difference embedded in the
real space. In particular every diagonal pair is bad even when `W = ⊥`. -/
noncomputable def badPairs (S : Finset (Grid n)) (W : Submodule ℝ (Space n)) :
    Finset (Grid n × Grid n) := by
  classical
  exact (S ×ˢ S).filter fun p => realGrid (p.1 - p.2) ∈ W

def OutsideHit (W : Submodule ℝ (Space n)) (p : Grid n × Grid n) (x : Grid n) : Prop :=
  realGrid (p.1 - p.2) ∉ W ∧ intDot (p.1 - p.2) x = 0

/-- Per first normal, a bad second normal is determined by the difference
`u-v`, which is a short lattice normal in `W`. -/
theorem card_badPairs_le (K : Set (Space n)) (R : ℝ)
    (S : Finset (Grid n)) (hS : ∀ u ∈ S, ShortNormal K R u)
    (W : Submodule ℝ (Space n)) (B : Finset (Grid n))
    (hB : ∀ z, realGrid z ∈ W → ShortNormal K (2 * R) z → z ∈ B) :
    (badPairs S W).card ≤ S.card * B.card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p : Grid n × Grid n => (p.1, p.1 - p.2))
  · intro p hp
    have hpair := Finset.mem_filter.mp (show p ∈ badPairs S W from hp)
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpair.1
    exact Finset.mem_product.mpr ⟨hu, hB _ hpair.2 ((hS _ hu).sub (hS _ hv))⟩
  · intro p _ q _ hpq
    change (p.1, p.1 - p.2) = (q.1, q.1 - q.2) at hpq
    obtain ⟨hfirst, hdiff⟩ := Prod.mk.inj hpq
    refine Prod.ext hfirst ?_
    funext i
    have hi := congrFun hfirst i
    have hdi := congrFun hdiff i
    change p.1 i - p.2 i = q.1 i - q.2 i at hdi
    omega

/-- Outside a fixed subspace, a nonzero proportion of the ordered normal
pairs still annihilates each lattice point. The estimate counts the diagonal
as bad and uses the numerical exclusion bound exactly once. -/
theorem outside_collision_lower_bound (K : Set (Space n)) {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Grid n)) (hS : ∀ u ∈ S, ShortNormal K R u)
    (W : Submodule ℝ (Space n)) (B : Finset (Grid n))
    (hB : ∀ z, realGrid z ∈ W → ShortNormal K (2 * R) z → z ∈ B)
    (hsmall : (B.card : ℝ) ≤ S.card / (8 * R))
    {x : Grid n} (hx : realGrid x ∈ K) :
    (S.card : ℝ)^2 / (6 * R) ≤
      (((S ×ˢ S).filter (OutsideHit W · x)).card : ℝ) := by
  classical
  let pairs := S ×ˢ S
  let hits := pairs.filter fun p => intDot p.1 x = intDot p.2 x
  let outside := pairs.filter (OutsideHit W · x)
  let bad := badPairs S W
  have hcover : hits ⊆ outside ∪ bad := by
    intro p hp
    obtain ⟨hpairs, heq⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_union.mpr
    by_cases hw : realGrid (p.1 - p.2) ∈ W
    · exact Or.inr (Finset.mem_filter.mpr ⟨hpairs, hw⟩)
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨hpairs, hw, by rw [intDot_sub_left, heq, sub_self]⟩)
  have hdecomp : (hits.card : ℝ) ≤ (outside.card : ℝ) + (bad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le outside bad)
  have hbad : (bad.card : ℝ) ≤ (S.card : ℝ)^2 / (8 * R) := calc
    _ ≤ (S.card : ℝ) * (B.card : ℝ) := by
      exact_mod_cast card_badPairs_le K R S hS W B hB
    _ ≤ (S.card : ℝ) * (S.card / (8 * R)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by rw [← mul_div_assoc, pow_two]
  have hfactor : (S.card : ℝ)^2 / (6 * R) ≤
      (S.card : ℝ)^2 / (3 * R) - (S.card : ℝ)^2 / (8 * R) := by
    have hbase : 0 ≤ (S.card : ℝ)^2 / R := by positivity
    rw [mul_comm (6 : ℝ) R, mul_comm (3 : ℝ) R, mul_comm (8 : ℝ) R,
      ← div_div, ← div_div, ← div_div]
    linarith
  have hcollision : (S.card : ℝ)^2 / (3 * R) ≤ (hits.card : ℝ) :=
    collision_lower_bound K hR S hS hx
  change _ ≤ (outside.card : ℝ)
  exact hfactor.trans (by linarith)

/-- A finite form of the picking step in R193. No spanning assumption on the
surviving lattice points is needed. The witness is a difference of two actual
members of `S`. -/
theorem exists_short_difference_with_large_section (K : Set (Space n)) {R : ℝ}
    (hR : 1 ≤ R) (S : Finset (Grid n)) (hSne : S.Nonempty)
    (hS : ∀ u ∈ S, ShortNormal K R u)
    (P : Finset (Grid n)) (hPne : P.Nonempty) (hP : ∀ x ∈ P, realGrid x ∈ K)
    (W : Submodule ℝ (Space n)) (B : Finset (Grid n))
    (hB : ∀ z, realGrid z ∈ W → ShortNormal K (2 * R) z → z ∈ B)
    (hsmall : (B.card : ℝ) ≤ S.card / (8 * R)) :
    ∃ u ∈ S, ∃ v ∈ S, realGrid (u - v) ∉ W ∧
      (P.card : ℝ) ≤ (6 * R) * ((P.filter (fun x => intDot (u - v) x = 0)).card : ℝ) := by
  classical
  let pairs := S ×ˢ S
  let count (p : Grid n × Grid n) := (P.filter (OutsideHit W p)).card
  let total (x : Grid n) := (pairs.filter (OutsideHit W · x)).card
  have hswap : (∑ p ∈ pairs, (count p : ℝ)) = ∑ x ∈ P, (total x : ℝ) := by
    simp_rw [count, total, ← Finset.sum_boole]
    exact Finset.sum_comm
  have hRpos : 0 < 6 * R := by linarith
  have hcountPair : (pairs.card : ℝ) = (S.card : ℝ)^2 := by
    simp [pairs, Finset.card_product, pow_two]
  have hmarginal : (∑ p ∈ pairs, (P.card : ℝ) / (6 * R)) =
      ∑ x ∈ P, (S.card : ℝ)^2 / (6 * R) := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcountPair]
    ring
  have hmasses : (∑ p ∈ pairs, (P.card : ℝ) / (6 * R)) ≤
      ∑ p ∈ pairs, (count p : ℝ) := by
    rw [hmarginal, hswap]
    apply Finset.sum_le_sum
    intro x hx
    exact outside_collision_lower_bound K hR S hS W B hB hsmall (hP x hx)
  obtain ⟨p, hp, hpBig⟩ :=
    Finset.exists_le_of_sum_le (Finset.Nonempty.product hSne hSne) hmasses
  have hnotin : realGrid (p.1 - p.2) ∉ W := by
    intro hin
    have hzero : count p = 0 := by simp [count, OutsideHit, hin, -realGrid_sub]
    rw [hzero, Nat.cast_zero] at hpBig
    have hpositive : 0 < (P.card : ℝ) / (6 * R) :=
      div_pos (by exact_mod_cast hPne.card_pos) hRpos
    exact (not_le_of_gt hpositive) hpBig
  have hcounts : count p = (P.filter (fun x => intDot (p.1 - p.2) x = 0)).card := by
    have hfilter : P.filter (OutsideHit W p) =
        P.filter (fun x => intDot (p.1 - p.2) x = 0) := by
      ext x
      simp only [Finset.mem_filter, OutsideHit, hnotin, not_false_eq_true, true_and]
    exact congrArg Finset.card hfilter
  rw [hcounts] at hpBig
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
  exact ⟨p.1, hu, p.2, hv, hnotin, by
    simpa only [mul_comm] using (div_le_iff₀ hRpos).1 hpBig⟩

/-- A real subspace generated by finitely many actual lattice normals. -/
def LatticeSpanned (W : Submodule ℝ (Space n)) : Prop :=
  ∃ D : Finset (Grid n), W = Submodule.span ℝ (realGrid '' (D : Set (Grid n)))

theorem latticeSpanned_bot : LatticeSpanned (⊥ : Submodule ℝ (Space n)) := by
  refine ⟨∅, ?_⟩
  simp

theorem LatticeSpanned.sup_normal {W : Submodule ℝ (Space n)}
    (hW : LatticeSpanned W) (z : Grid n) : LatticeSpanned (W ⊔ ℝ ∙ realGrid z) := by
  obtain ⟨D, rfl⟩ := hW
  refine ⟨insert z D, ?_⟩
  rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Points annihilated by all of the chosen normals in `W`. -/
noncomputable def sectionPoints (P : Finset (Grid n)) (W : Submodule ℝ (Space n)) :
    Finset (Grid n) :=
  P.filter fun x => W ≤ (evaluation (realGrid x)).ker

@[simp] theorem sectionPoints_bot (P : Finset (Grid n)) : sectionPoints P ⊥ = P := by
  simp [sectionPoints]

theorem zero_mem_sectionPoints {P : Finset (Grid n)} (hzero : 0 ∈ P)
    (W : Submodule ℝ (Space n)) : 0 ∈ sectionPoints P W := by
  refine Finset.mem_filter.mpr ⟨hzero, ?_⟩
  intro u hu
  rw [LinearMap.mem_ker, realGrid_zero]
  change (∑ i, u i * (0 : ℝ)) = 0
  simp

theorem sectionPoints_add_normal (P : Finset (Grid n)) (W : Submodule ℝ (Space n))
    (z : Grid n) :
    sectionPoints P (W ⊔ ℝ ∙ realGrid z) =
      (sectionPoints P W).filter (fun x => intDot z x = 0) := by
  ext x
  simp only [sectionPoints, Finset.mem_filter, sup_le_iff,
    Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, evaluation_realGrid, Int.cast_eq_zero]
  tauto

/-- Iterate the actual collision witnesses. The low-rank exclusion count is
a separate premise, evaluated on each encountered lattice span. -/
theorem iterate_short_normal_collisions (K : Set (Space n)) {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Grid n)) (hSne : S.Nonempty) (hS : ∀ u ∈ S, ShortNormal K R u)
    (P : Finset (Grid n)) (hzero : 0 ∈ P) (hP : ∀ x ∈ P, realGrid x ∈ K) (j : ℕ)
    (hLow : ∀ W : Submodule ℝ (Space n), LatticeSpanned W → Module.finrank ℝ W < j →
      ∃ B : Finset (Grid n),
        (∀ z, realGrid z ∈ W → ShortNormal K (2 * R) z → z ∈ B) ∧
        (B.card : ℝ) ≤ S.card / (8 * R)) :
    ∃ W : Submodule ℝ (Space n), LatticeSpanned W ∧ Module.finrank ℝ W = j ∧
      (P.card : ℝ) ≤ (6 * R)^j * ((sectionPoints P W).card : ℝ) := by
  have step : ∀ i ≤ j, ∃ W : Submodule ℝ (Space n),
      LatticeSpanned W ∧ Module.finrank ℝ W = i ∧
      (P.card : ℝ) ≤ (6 * R)^i * ((sectionPoints P W).card : ℝ) := by
    intro i
    induction i with
    | zero =>
        intro _
        exact ⟨⊥, latticeSpanned_bot, by simp, by simp⟩
    | succ i previous =>
        intro hi
        have hilt : i < j := hi
        obtain ⟨W, hW, hdim, hcount⟩ := previous hilt.le
        obtain ⟨B, hB, hsmall⟩ := hLow W hW (hdim ▸ hilt)
        obtain ⟨u, hu, v, hv, hout, hsurvive⟩ := exists_short_difference_with_large_section
          K hR S hSne hS (sectionPoints P W) ⟨0, zero_mem_sectionPoints hzero W⟩
          (fun x hx => hP x (Finset.mem_filter.mp hx).1) W B hB hsmall
        let z := u - v
        have hdis : Disjoint W (ℝ ∙ realGrid z) := Submodule.disjoint_span_singleton_of_notMem hout
        have hz : realGrid z ≠ 0 := fun h => hout (h ▸ W.zero_mem)
        have hdimNext := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ realGrid z)
        rw [hdis.eq_bot, finrank_span_singleton hz, finrank_bot, add_zero, hdim] at hdimNext
        rw [← sectionPoints_add_normal P W z] at hsurvive
        refine ⟨W ⊔ ℝ ∙ realGrid z, hW.sup_normal z, hdimNext, ?_⟩
        calc
          _ ≤ (6 * R)^i * ((sectionPoints P W).card : ℝ) := hcount
          _ ≤ (6 * R)^i * ((6 * R) * ((sectionPoints P (W ⊔ ℝ ∙ realGrid z)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsurvive (by positivity)
          _ = _ := by rw [pow_succ]; ring
  exact step j le_rfl

/-- Check the numerical loss in (5) against the full normal sample. The power
of two comparison is `19 + 6*n + 19*r ≤ 16*n` when `2*(r+1) ≤ n`. -/
theorem moderate_volume_bad_ratio {T : ℝ} (hT : 1 ≤ T) {n r : ℕ}
    (hvol : T ≤ (16 : ℝ)^n) (hr : 2 * (r + 1) ≤ n) {N B : ℕ}
    (hN : ((2 : ℝ)^16)^n ≤ (N : ℝ))
    (hB : (B : ℝ) ≤ (4 : ℝ)^n * (8 * (2 : ℝ)^16)^r) :
    (B : ℝ) ≤ (N : ℝ) / (8 * ((2 : ℝ)^16 * T)) := by
  have hpos : 0 < 8 * ((2 : ℝ)^16 * T) := by positivity
  have hexp : 19 + 6*n + 19*r ≤ 16*n := by omega
  apply (le_div_iff₀ hpos).2
  calc
    (B : ℝ) * (8 * ((2 : ℝ)^16 * T)) ≤
        ((4 : ℝ)^n * (8 * (2 : ℝ)^16)^r) * (8 * ((2 : ℝ)^16 * (16 : ℝ)^n)) := by
      gcongr
    _ = (2 : ℝ)^(19 + 6*n + 19*r) := by
      rw [← mul_assoc (8 : ℝ), show (8 : ℝ) * (2 : ℝ)^16 = (2 : ℝ)^19 by norm_num,
        show (16 : ℝ) = (2 : ℝ)^4 by norm_num, show (4 : ℝ) = (2 : ℝ)^2 by norm_num]
      simp only [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ (2 : ℝ)^(16*n) := pow_le_pow_right₀ (by norm_num) hexp
    _ = ((2 : ℝ)^16)^n := pow_mul _ _ _
    _ ≤ (N : ℝ) := hN

/-- The actual coordinate dot-product bilinear form. -/
def dotBilin : LinearMap.BilinForm ℝ (Space n) where
  toFun := evaluation
  map_add' x y := by
    apply LinearMap.ext
    intro u
    change (∑ i, u i * (x i + y i)) = (∑ i, u i * x i) + ∑ i, u i * y i
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro u
    change (∑ i, u i * (c * x i)) = c * (∑ i, u i * x i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem evaluation_swap (u x : Space n) : evaluation u x = evaluation x u := by
  change (∑ i, x i * u i) = ∑ i, u i * x i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem evaluation_single (x : Space n) (i : Fin n) :
    evaluation x (Pi.single i 1) = x i := by
  change (∑ j, Pi.single (M := fun _ : Fin n => ℝ) i 1 j * x j) = x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem dotBilin_nondegenerate : (dotBilin (n := n)).Nondegenerate := by
  refine ⟨?_, ?_⟩
  · intro x hx
    funext i
    exact (evaluation_single x i).symm.trans (hx (Pi.single i 1))
  · intro x hx
    funext i
    exact ((evaluation_single x i).symm.trans (evaluation_swap x _)).trans (hx (Pi.single i 1))

/-- The actual real central section: the orthogonal complement of the span of
the chosen normals. -/
def centralSection (W : Submodule ℝ (Space n)) : Submodule ℝ (Space n) :=
  dotBilin.orthogonal W

theorem mem_centralSection_iff (W : Submodule ℝ (Space n)) (x : Space n) :
    x ∈ centralSection W ↔ W ≤ (evaluation x).ker := by
  rw [centralSection, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h u hu
    exact (evaluation_swap x u).trans (h u hu)
  · intro h u hu
    exact (evaluation_swap u x).trans (h hu)

theorem finrank_centralSection (W : Submodule ℝ (Space n)) :
    Module.finrank ℝ (centralSection W) = n - Module.finrank ℝ W := by
  rw [centralSection, LinearMap.BilinForm.finrank_orthogonal dotBilin_nondegenerate]
  exact congrArg (· - Module.finrank ℝ W) (Module.finrank_fin_fun ℝ)

theorem sectionPoints_eq_filter_centralSection (P : Finset (Grid n))
    (W : Submodule ℝ (Space n)) :
    sectionPoints P W = P.filter (fun x => realGrid x ∈ centralSection W) := by
  ext x
  simp only [sectionPoints, Finset.mem_filter, mem_centralSection_iff]

/-- Moderate-volume R193 extraction with the two geometric lattice-count
inequalities supplied. This is a central real section of dimension `n-j`;
the result also tracks that its normal space is spanned by lattice vectors. -/
theorem moderate_volume_slice_of_lattice_counts (K : Set (Space n)) {T : ℝ}
    (hT : 1 ≤ T) (hvol : T ≤ (16 : ℝ)^n)
    (S P : Finset (Grid n)) (hzero : 0 ∈ P) (hP : ∀ x ∈ P, realGrid x ∈ K)
    (hS : ∀ u ∈ S, ShortNormal K ((2 : ℝ)^16 * T) u)
    (hN : ((2 : ℝ)^16)^n ≤ (S.card : ℝ))
    (j : ℕ) (hj : 2 * j ≤ n)
    (hLow : ∀ W : Submodule ℝ (Space n), LatticeSpanned W → Module.finrank ℝ W < j →
      ∃ B : Finset (Grid n),
        (∀ z, realGrid z ∈ W → ShortNormal K (2 * ((2 : ℝ)^16 * T)) z → z ∈ B) ∧
        (B.card : ℝ) ≤ (4 : ℝ)^n * (8 * (2 : ℝ)^16)^(Module.finrank ℝ W)) :
    ∃ W : Submodule ℝ (Space n),
      LatticeSpanned W ∧ Module.finrank ℝ W = j ∧ Module.finrank ℝ (centralSection W) = n - j ∧
      (P.card : ℝ) ≤ (6 * ((2 : ℝ)^16 * T))^j *
        ((P.filter (fun x => realGrid x ∈ centralSection W)).card : ℝ) := by
  have hR : 1 ≤ (2 : ℝ)^16 * T := calc
    1 ≤ (2 : ℝ)^16 * 1 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)
  have hSpos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hSpos)
  obtain ⟨W, hW, hdim, hcount⟩ := iterate_short_normal_collisions
      K hR S hSne hS P hzero hP j (fun W hW hdim => by
        obtain ⟨B, hcover, hcard⟩ := hLow W hW hdim
        exact ⟨B, hcover, moderate_volume_bad_ratio hT hvol (by omega) hN hcard⟩)
  refine ⟨W, hW, hdim, (finrank_centralSection W).trans (by rw [hdim]), ?_⟩
  exact (sectionPoints_eq_filter_centralSection P W) ▸ hcount

/-- The polar given by the unit upper bound on the ordinary Euclidean pairing.
For a symmetric body the one-sided definition also bounds the absolute value. -/
def closedPolar (K : Set (Space n)) : Set (Space n) :=
  {u | ∀ x ∈ K, evaluation x u ≤ 1}

open scoped Pointwise

/-- Identify the short-normal predicate with actual membership in a positive
dilate of the closed polar. This step uses symmetry, not any volume bound. -/
theorem shortNormal_iff_mem_scaled_polar {K : Set (Space n)}
    (hsymm : ∀ x ∈ K, -x ∈ K) {R : ℝ} (hR : 0 < R) (u : Grid n) :
    ShortNormal K R u ↔ realGrid u ∈ R • closedPolar K := by
  constructor
  · intro hu
    refine Set.mem_smul_set.mpr ⟨R⁻¹ • realGrid u, ?_, ?_⟩
    · intro x hx
      rw [map_smul, smul_eq_mul]
      calc
        _ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hu x hx)) (inv_nonneg.mpr hR.le)
        _ = 1 := inv_mul_cancel₀ hR.ne'
    · rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  · intro hu
    obtain ⟨v, hv, heq⟩ := Set.mem_smul_set.mp hu
    intro x hx
    have hneg : evaluation (-x) v = -evaluation x v := by
      change dotBilin (-x) v = -(dotBilin x v)
      rw [map_neg, LinearMap.neg_apply]
    have hl := hv (-x) (hsymm x hx)
    rw [hneg] at hl
    have habs : |evaluation x v| ≤ 1 := abs_le.mpr ⟨by linarith, hv x hx⟩
    rw [← heq, map_smul, smul_eq_mul, abs_mul, abs_of_pos hR]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left habs hR.le

theorem realGrid_injective : Function.Injective (@realGrid n) := by
  intro u v huv
  funext i
  have hi := congrFun huv i
  change (u i : ℝ) = (v i : ℝ) at hi
  exact_mod_cast hi

/-- With an exhaustive finite enumeration of the body's lattice points, the
filtered count is exactly the cardinal of the real lattice section. -/
theorem card_sectionPoints_eq_ncard (K : Set (Space n)) (P : Finset (Grid n))
    (hP : ∀ z, z ∈ P ↔ realGrid z ∈ K) (W : Submodule ℝ (Space n)) :
    (sectionPoints P W).card =
      (K ∩ (centralSection W : Set (Space n)) ∩ Set.range (@realGrid n)).ncard := by
  have hset : realGrid '' (sectionPoints P W : Set (Grid n)) =
      K ∩ (centralSection W : Set (Space n)) ∩ Set.range (@realGrid n) := by
    rw [sectionPoints_eq_filter_centralSection]
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, Set.mem_range]
    constructor
    · rintro ⟨z, ⟨hz, hzW⟩, rfl⟩
      exact ⟨⟨(hP z).mp hz, hzW⟩, ⟨z, rfl⟩⟩
    · rintro ⟨⟨hyK, hyW⟩, z, rfl⟩
      exact ⟨z, ⟨(hP z).mpr hyK, hyW⟩, rfl⟩
  rw [← hset, Set.ncard_image_of_injective _ realGrid_injective, Set.ncard_coe_finset]

/-- Every diagonal pair is excluded, even when the previous span is zero. -/
theorem diagonal_bad (S : Finset (Grid n)) (W : Submodule ℝ (Space n))
    {u : Grid n} (hu : u ∈ S) : (u, u) ∈ badPairs S W := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, by simp⟩

end KiwiLean.R193UpperCollision
