module

public import KiwiLean.Wave2_6LiftData
public import KiwiLean.Wave2_6Orthants

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Extreme points of the opposite-orthant lift

On each nonzero height, an integer objective first selects the height and
then a base-plane objective selects a generator within it. At height zero
the base-plane objective comes first. A vertical objective then distinguishes
zero from its only possible nonzero side over the same base vertex.
-/

@[expose] public section

namespace KiwiLean.Wave2_6

open Finset Set

/-- On a finite set, a lexicographic pair of integer-valued linear objectives
gives an ordinary strict exposing objective. -/
private theorem extreme_of_integer_lex {X E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset X) (embed : X → E) {p : X} (hp : p ∈ S)
    (f g : E →ₗ[ℝ] ℝ) (F G : X → ℤ)
    (hf : ∀ x, f (embed x) = (F x : ℝ)) (hg : ∀ x, g (embed x) = (G x : ℝ))
    (hlex : ∀ q ∈ S, q ≠ p → F q < F p ∨ F q = F p ∧ G q < G p) :
    embed p ∈ (convexHull ℝ (embed '' (S : Set X))).extremePoints ℝ := by
  let B : ℤ := ∑ q ∈ S, |G q - G p|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hgBound (q : X) (hq : q ∈ S) : G q - G p ≤ B :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun q => |G q - G p|)
      (fun _ _ => abs_nonneg _) hq)
  let objective := ((B + 1 : ℤ) : ℝ) • f + g
  apply mem_extremePoints_convexHull_of_strict_linear (mem_image_of_mem _ hp) objective
  rintro _ ⟨q, hq, rfl⟩ hne
  have hn : q ≠ p := fun h => hne (congrArg embed h)
  have hobj (x : X) : objective (embed x) = (((B + 1) * F x + G x : ℤ) : ℝ) := by
    simp only [objective, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hf, hg,
      Int.cast_add, Int.cast_mul]
  rw [hobj, hobj]
  have hlt : (B + 1) * F q + G q < (B + 1) * F p + G p := by
    rcases hlex q hq hn with hF | ⟨hF, hG⟩
    · have hgap : F q + 1 ≤ F p := by omega
      have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ B + 1 by omega)
      rw [mul_add, mul_one] at hmul
      have hG := hgBound q hq
      omega
    · rw [hF]
      omega
  exact_mod_cast hlt

private def heightDot {r : ℕ} (w z : Fin r → ℤ) : ℤ :=
  ∑ i, w i * z i

private def heightDirection {r : ℕ} (z : Fin r → ℤ) : Fin r → ℤ :=
  fun i => if z i = 0 then -1 else (r : ℤ) + 1

private theorem heightDirection_main {r : ℕ} {z : Fin r → ℤ}
    (hz : ∀ i, z i = 0 ∨ z i = 1) (hne : z ≠ 0) :
    (r : ℤ) < heightDot (heightDirection z) z := by
  have hex : ∃ i, z i ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨j, hj⟩ := hex
  have hj1 : z j = 1 := (hz j).resolve_left hj
  have hnonneg (i : Fin r) : 0 ≤ heightDirection z i * z i := by
    rcases hz i with hi | hi <;> simp [heightDirection, hi]
    omega
  have hsum : heightDirection z j * z j ≤ heightDot (heightDirection z) z :=
    Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)
  simp [heightDirection, hj1] at hsum
  omega

private theorem heightDirection_own_side {r : ℕ} {z y : Fin r → ℤ}
    (hz : ∀ i, z i = 0 ∨ z i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1) (hne : y ≠ z) :
    heightDot (heightDirection z) y < heightDot (heightDirection z) z := by
  have hle (i : Fin r) : heightDirection z i * y i ≤ heightDirection z i * z i := by
    rcases hz i with hzi | hzi <;> rcases hy i with hyi | hyi <;>
      simp [heightDirection, hzi, hyi]
    omega
  have hex : ∃ i, y i ≠ z i := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨j, hj⟩ := hex
  have hlt : heightDirection z j * y j < heightDirection z j * z j := by
    rcases hz j with hzj | hzj <;> rcases hy j with hyj | hyj <;>
      simp [heightDirection, hzj, hyj] at hj ⊢
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩

private theorem heightDirection_opposite_side {r : ℕ} {z y : Fin r → ℤ}
    (hz : ∀ i, z i = 0 ∨ z i = 1) (hy : ∀ i, y i = 0 ∨ y i = -1) (hne : z ≠ 0) :
    heightDot (heightDirection z) y < heightDot (heightDirection z) z := by
  have hle (i : Fin r) : heightDirection z i * y i ≤ 1 := by
    rcases hz i with hzi | hzi <;> rcases hy i with hyi | hyi <;>
      simp [heightDirection, hzi, hyi]
    omega
  have hsum : heightDot (heightDirection z) y ≤ (r : ℤ) := by
    simpa only [heightDot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => hle i))
  exact hsum.trans_lt (heightDirection_main hz hne)

private theorem heightDot_neg {r : ℕ} (w z : Fin r → ℤ) :
    heightDot (-w) z = heightDot w (-z) := by
  simp only [heightDot, Pi.neg_apply, neg_mul, mul_neg]

private def baseObjective {r : ℕ} (w : Point4) : RLift r →ₗ[ℝ] ℝ :=
  (exposingFunctional w).comp (LinearMap.fst ℝ _ _)

private def heightObjective {r : ℕ} (w : Fin r → ℤ) : RLift r →ₗ[ℝ] ℝ :=
  (exposingFunctional w).comp (LinearMap.snd ℝ _ _)

private theorem baseObjective_liftEmbed {r : ℕ} (w : Point4) (p : ZLift r) :
    baseObjective w (liftEmbed p) = (dot4 w p.1 : ℝ) :=
  exposingFunctional_cast w p.1

private theorem heightObjective_liftEmbed {r : ℕ} (w : Fin r → ℤ) (p : ZLift r) :
    heightObjective w (liftEmbed p) = (heightDot w p.2 : ℝ) :=
  exposingFunctional_cast w p.2

private theorem generator_cases {r : ℕ} {P N : Finset Point4} {p : ZLift r} :
    p ∈ liftGenerators r P N ↔
      (p.1 ∈ V4 ∧ p.2 = 0) ∨ (p.1 ∈ P ∧ p.2 ∈ positiveCorners r) ∨
        (p.1 ∈ N ∧ p.2 ∈ negativeCorners r) := by
  rcases p with ⟨x, z⟩
  simp only [liftGenerators, baseGenerators, positiveGenerators, negativeGenerators,
    Finset.mem_union, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_singleton, or_assoc]

private theorem sum_pos_of_coords {r : ℕ} (z : Fin r → ℤ)
    (h : ∀ i, 0 ≤ z i) (hne : z ≠ 0) : 0 < ∑ i, z i := by
  have hex : ∃ i, z i ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨i, hi⟩ := hex
  exact (lt_of_le_of_ne (h i) (Ne.symm hi)).trans_le
    (Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i))

private theorem sum_positiveCorners {r : ℕ} {z : Fin r → ℤ} (h : z ∈ positiveCorners r) :
    0 < ∑ i, z i := by
  obtain ⟨hne, hcoord⟩ := mem_positiveCorners_iff.mp h
  exact sum_pos_of_coords z (fun i => by rcases hcoord i with hi | hi <;> simp [hi]) hne

private theorem sum_negativeCorners {r : ℕ} {z : Fin r → ℤ} (h : z ∈ negativeCorners r) :
    (∑ i, z i) < 0 := by
  obtain ⟨hne, hcoord⟩ := mem_negativeCorners_iff.mp h
  have hs := sum_pos_of_coords (-z) (fun i => by rcases hcoord i with hi | hi <;> simp [hi])
    (by simpa using hne)
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hs
  omega

private theorem V4_exposes_with_extras {p : Point4} (hp : p ∈ V4) :
    ∃ w : Point4, ∀ q ∈ V4 ∪ E4, q ≠ p → dot4 w q < dot4 w p := by
  obtain ⟨w, hw⟩ := V4_exposes p hp
  refine ⟨w, fun q hq hne => ?_⟩
  rcases Finset.mem_union.mp hq with hV | hE
  · exact hw q hV hne
  obtain ⟨u, hu, v, hv, huv, hmid⟩ := E4_midpoints q hE
  have hsum : dot4 w u + dot4 w v = 2 * dot4 w q := by
    unfold dot4
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_add, hmid]
    ac_rfl
  have hb (x : Point4) (hx : x ∈ V4) : dot4 w x ≤ dot4 w p := by
    obtain rfl | he := eq_or_ne x p
    · rfl
    · exact (hw x hx he).le
  by_cases he : u = p
  · have hne' : v ≠ p := fun hvp => huv (he.trans hvp.symm)
    have vl := hw v hv hne'
    have ul := hb u hu
    omega
  · have ul := hw u hu he
    have vl := hb v hv
    omega

private theorem lift_base_extreme {r : ℕ} {P N : Finset Point4}
    (hP : P ⊆ V4 ∪ E4) (hN : N ⊆ V4 ∪ E4)
    (hdisj : Disjoint (P ∩ V4) (N ∩ V4))
    {x : Point4} (hx : x ∈ V4) :
    liftEmbed (x, (0 : Fin r → ℤ)) ∈ (liftHull r P N).extremePoints ℝ := by
  classical
  let p : ZLift r := (x, 0)
  obtain ⟨w, hw⟩ := V4_exposes_with_extras hx
  let t : ℤ := if x ∈ P then -1 else 1
  let v : Fin r → ℤ := fun _ => t
  have hp : p ∈ liftGenerators r P N := generator_cases.mpr (Or.inl ⟨hx, rfl⟩)
  change liftEmbed p ∈ (convexHull ℝ (liftEmbed '' (liftGenerators r P N : Set _))).extremePoints ℝ
  apply extreme_of_integer_lex (liftGenerators r P N) liftEmbed hp
    (baseObjective w) (heightObjective v) (fun q => dot4 w q.1) (fun q => heightDot v q.2)
    (baseObjective_liftEmbed w) (heightObjective_liftEmbed v)
  intro q hq hne
  by_cases he : q.1 = x
  · refine Or.inr ⟨he.symm ▸ rfl, ?_⟩
    have hp0 : heightDot v p.2 = 0 := by simp [heightDot, p]
    rw [hp0]
    rcases generator_cases.mp hq with hb | hplus | hminus
    · exact (hne (Prod.ext he hb.2)).elim
    · have hxP : x ∈ P := he ▸ hplus.1
      have hsum := sum_positiveCorners hplus.2
      change (∑ i, t * q.2 i) < 0
      rw [← mul_sum, show t = -1 from ite_eq_left hxP, neg_one_mul]
      omega
    · have hxN : x ∈ N := he ▸ hminus.1
      have hxP : x ∉ P := fun hp' => Finset.disjoint_left.mp hdisj
        (Finset.mem_inter.mpr ⟨hp', hx⟩) (Finset.mem_inter.mpr ⟨hxN, hx⟩)
      change (∑ i, t * q.2 i) < 0
      rw [← mul_sum, show t = 1 from ite_eq_right hxP, one_mul]
      exact sum_negativeCorners hminus.2
  · apply Or.inl
    apply hw q.1 _ he
    rcases generator_cases.mp hq with hb | hplus | hminus
    · exact Finset.mem_union_left _ hb.1
    · exact hP hplus.1
    · exact hN hminus.1

private theorem lift_positive_extreme {r : ℕ} {P N : Finset Point4} {p : ZLift r}
    (hp : p.1 ∈ P) (hz : p.2 ∈ positiveCorners r)
    (w : Point4) (hw : ∀ x ∈ P, x ≠ p.1 → dot4 w x < dot4 w p.1) :
    liftEmbed p ∈ (liftHull r P N).extremePoints ℝ := by
  let v := heightDirection p.2
  have hs : p ∈ liftGenerators r P N := generator_cases.mpr (Or.inr (Or.inl ⟨hp, hz⟩))
  obtain ⟨hz0, hzc⟩ := mem_positiveCorners_iff.mp hz
  change liftEmbed p ∈ (convexHull ℝ (liftEmbed '' (liftGenerators r P N : Set _))).extremePoints ℝ
  apply extreme_of_integer_lex (liftGenerators r P N) liftEmbed hs
    (heightObjective v) (baseObjective w) (fun q => heightDot v q.2) (fun q => dot4 w q.1)
    (heightObjective_liftEmbed v) (baseObjective_liftEmbed w)
  intro q hq hne
  rcases generator_cases.mp hq with hb | hplus | hminus
  · exact Or.inl (heightDirection_opposite_side hzc (fun i => Or.inl (by simp [hb.2])) hz0)
  · by_cases he : q.2 = p.2
    · exact Or.inr ⟨congrArg (heightDot v) he, hw _ hplus.1 (fun hh => hne (Prod.ext hh he))⟩
    · exact Or.inl (heightDirection_own_side hzc (mem_positiveCorners_iff.mp hplus.2).2 he)
  · exact Or.inl (heightDirection_opposite_side hzc (mem_negativeCorners_iff.mp hminus.2).2 hz0)

private theorem lift_negative_extreme {r : ℕ} {P N : Finset Point4} {p : ZLift r}
    (hp : p.1 ∈ N) (hz : p.2 ∈ negativeCorners r)
    (w : Point4) (hw : ∀ x ∈ N, x ≠ p.1 → dot4 w x < dot4 w p.1) :
    liftEmbed p ∈ (liftHull r P N).extremePoints ℝ := by
  let v := -(heightDirection (-p.2))
  have hs : p ∈ liftGenerators r P N := generator_cases.mpr (Or.inr (Or.inr ⟨hp, hz⟩))
  have hz' := mem_negativeCorners_iff.mp hz
  have hz0 : -p.2 ≠ 0 := by simpa using hz'.1
  have hzc : ∀ i, (-p.2) i = 0 ∨ (-p.2) i = 1 := fun i => by
    rcases hz'.2 i with h | h <;> simp [h]
  have score (z : Fin r → ℤ) : heightDot v z = heightDot (heightDirection (-p.2)) (-z) :=
    heightDot_neg _ _
  change liftEmbed p ∈ (convexHull ℝ (liftEmbed '' (liftGenerators r P N : Set _))).extremePoints ℝ
  apply extreme_of_integer_lex (liftGenerators r P N) liftEmbed hs
    (heightObjective v) (baseObjective w) (fun q => heightDot v q.2) (fun q => dot4 w q.1)
    (heightObjective_liftEmbed v) (baseObjective_liftEmbed w)
  intro q hq hne
  rw [score, score]
  rcases generator_cases.mp hq with hb | hplus | hminus
  · exact Or.inl (heightDirection_opposite_side hzc (fun i => Or.inl (by simp [hb.2])) hz0)
  · have hy : ∀ i, (-q.2) i = 0 ∨ (-q.2) i = -1 := fun i => by
      rcases (mem_positiveCorners_iff.mp hplus.2).2 i with h | h <;> simp [h]
    exact Or.inl (heightDirection_opposite_side hzc hy hz0)
  · by_cases he : q.2 = p.2
    · exact Or.inr ⟨by rw [he], hw _ hminus.1 (fun hh => hne (Prod.ext hh he))⟩
    · have hy : ∀ i, (-q.2) i = 0 ∨ (-q.2) i = 1 := fun i => by
        rcases (mem_negativeCorners_iff.mp hminus.2).2 i with h | h <;> simp [h]
      exact Or.inl (heightDirection_own_side hzc hy (fun h => he (neg_injective h)))

/-- Every generator is exposed in the opposite-orthant lift. The side
supports may share base nonvertices, but they cannot share a vertex of the
base polytope. -/
theorem liftHull_extremePoints (r : ℕ) (P N : Finset Point4)
    (hP : P ⊆ V4 ∪ E4) (hN : N ⊆ V4 ∪ E4)
    (hdisj : Disjoint (P ∩ V4) (N ∩ V4))
    (hexP : ∀ x ∈ P, ∃ w : Point4, ∀ y ∈ P, y ≠ x → dot4 w y < dot4 w x)
    (hexN : ∀ x ∈ N, ∃ w : Point4, ∀ y ∈ N, y ≠ x → dot4 w y < dot4 w x) :
    (liftHull r P N).extremePoints ℝ = liftEmbed '' (liftGenerators r P N : Set _) := by
  refine subset_antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨p, hp, rfl⟩
  rcases generator_cases.mp hp with hb | hplus | hminus
  · have he : p = (p.1, 0) := Prod.ext rfl hb.2
    rw [he]
    exact lift_base_extreme hP hN hdisj hb.1
  · obtain ⟨w, hw⟩ := hexP p.1 hplus.1
    exact lift_positive_extreme hplus.1 hplus.2 w hw
  · obtain ⟨w, hw⟩ := hexN p.1 hminus.1
    exact lift_negative_extreme hminus.1 hminus.2 w hw

/-- For the certified opposite-orthant construction, the real extreme
points are exactly the vertices from the three generator families. -/
theorem liftHull_Qplus4_Qminus4_extremePoints (r : ℕ) :
    (liftHull r Qplus4 Qminus4).extremePoints ℝ =
      liftEmbed '' (liftGenerators r Qplus4 Qminus4 : Set _) :=
  liftHull_extremePoints r Qplus4 Qminus4 Qplus4_subset Qminus4_subset Qplus4_Qminus4_old_disjoint
    Qplus4_exposes Qminus4_exposes

/-- The exact number of extreme points of the certified lift in dimension `r+4`. -/
theorem liftHull_Qplus4_Qminus4_vertex_count (r : ℕ) :
    ((liftHull r Qplus4 Qminus4).extremePoints ℝ).ncard = 2^(r+5)+5 := by
  rw [liftHull_Qplus4_Qminus4_extremePoints, Set.ncard_image_of_injective _ liftEmbed_injective,
    Set.ncard_coe_finset, card_liftGenerators r card_Qplus4 card_Qminus4]

#print axioms liftHull_extremePoints
#print axioms liftHull_Qplus4_Qminus4_vertex_count

end KiwiLean.Wave2_6
