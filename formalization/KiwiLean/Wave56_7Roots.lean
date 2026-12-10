module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Pairwise
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Exact root counts from alternating signs and the Cayley map. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Polynomial Set Finset

/-- A nonzero polynomial has its full degree in simple, strictly negative
real roots. -/
structure DistinctNegativeRoots (p : ℝ[X]) (n : ℕ) : Prop where
  ne_zero : p ≠ 0
  degree : p.natDegree = n
  card : p.roots.card = n
  nodup : p.roots.Nodup
  negative : ∀ x ∈ p.roots, x < 0

theorem DistinctNegativeRoots.splits {p : ℝ[X]} {n : ℕ} (h : DistinctNegativeRoots p n) :
    p.Splits :=
  splits_iff_card_roots.mpr (h.card.trans h.degree.symm)

/-- A nonzero scalar factor does not change the degree or the root multiset. -/
theorem DistinctNegativeRoots.of_nonzero_scale {p : ℝ[X]} {a : ℝ} {n : ℕ}
    (h : DistinctNegativeRoots (C a*p) n) (ha : a ≠ 0) : DistinctNegativeRoots p n := by
  have hp : p ≠ 0 := fun he => h.ne_zero (by simp [he])
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · simpa only [natDegree_C_mul ha] using h.degree
  · simpa only [roots_C_mul _ ha] using h.card
  · simpa only [roots_C_mul _ ha] using h.nodup
  · simpa only [roots_C_mul _ ha] using h.negative

/-- A full degree's worth of distinct real witnesses counts every root,
including multiplicity. -/
theorem distinct_negative_roots_of_finset {p : ℝ[X]} {n : ℕ}
    (hP : p ≠ 0) (hdegree : p.natDegree ≤ n) (s : Finset ℝ) (hs : s.card = n)
    (hneg : ∀ x ∈ s, x < 0) (hroot : ∀ x ∈ s, p.eval x = 0) : DistinctNegativeRoots p n := by
  have hsub : s.val ≤ p.roots := (Multiset.le_iff_subset s.nodup).mpr fun x hx =>
    mem_roots'.mpr ⟨hP,hroot x hx⟩
  have hcard := Multiset.card_le_card hsub
  change s.card ≤ p.roots.card at hcard
  have hrootCard := p.card_roots'
  have he : s.val = p.roots := Multiset.eq_of_le_of_card_le hsub (by
    change p.roots.card ≤ s.card
    omega)
  refine ⟨hP, by omega, by omega, he ▸ s.nodup, ?_⟩
  intro x hx
  have hx' : x ∈ s.val := he.symm ▸ hx
  exact hneg x hx'

theorem distinct_negative_roots_of_injection {p : ℝ[X]} {n : ℕ}
    (hP : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (x : Fin n → ℝ) (hx : Function.Injective x)
    (hneg : ∀ i, x i < 0) (hroot : ∀ i, p.eval (x i) = 0) : DistinctNegativeRoots p n := by
  classical
  let s : Finset ℝ := Finset.univ.image x
  have hs : s.card = n := by
    dsimp only [s]
    rw [card_image_of_injective _ hx, card_univ, Fintype.card_fin]
  refine distinct_negative_roots_of_finset hP hdegree s hs ?_ ?_
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact hneg i
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact hroot i

/-- A sign change at the two endpoints gives a root in the open interval. -/
theorem exists_root_between_opposite_signs (p : ℝ[X]) {a b : ℝ}
    (hab : a < b) (hsgn : p.eval a * p.eval b < 0) :
    ∃ t, a < t ∧ t < b ∧ p.eval t = 0 := by
  have hI : (0 : ℝ) ∈ p.eval '' Icc a b := by
    rcases mul_neg_iff.mp hsgn with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact intermediate_value_Icc' hab.le p.continuous.continuousOn ⟨hb.le,ha.le⟩
    · exact intermediate_value_Icc hab.le p.continuous.continuousOn ⟨ha.le,hb.le⟩
  obtain ⟨t,hmem,he⟩ := hI
  have ha : a ≠ t := fun h => by
    have : p.eval a = 0 := h.symm ▸ he
    rw [this,zero_mul] at hsgn
    exact lt_irrefl 0 hsgn
  have hb : t ≠ b := fun h => by
    have : p.eval b = 0 := h ▸ he
    rw [this,mul_zero] at hsgn
    exact lt_irrefl 0 hsgn
  exact ⟨t,lt_of_le_of_ne hmem.1 ha,lt_of_le_of_ne hmem.2 hb,he⟩

/-- A strictly increasing sign grid gives ordered, distinct roots in its
successive open intervals. -/
theorem exists_roots_of_increasing_sign_grid {n : ℕ} (p : ℝ[X]) (x : Fin (n+1) → ℝ)
    (hx : StrictMono x) (hs : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    ∃ z : Fin n → ℝ, StrictMono z ∧
      ∀ i, x i.castSucc < z i ∧ z i < x i.succ ∧ p.eval (z i) = 0 := by
  classical
  have h (i : Fin n) := exists_root_between_opposite_signs p
    (hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (hs i)
  choose z hleft hright hzero using h
  refine ⟨z, fun i j hij => ?_, fun i => ⟨hleft i,hright i,hzero i⟩⟩
  have hij' : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hij)
  exact (hright i).trans ((hx.monotone hij').trans_lt (hleft j))

/-- The same root grid with reversed order. -/
theorem exists_roots_of_decreasing_sign_grid {n : ℕ} (p : ℝ[X]) (x : Fin (n+1) → ℝ)
    (hx : StrictAnti x) (hs : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    ∃ z : Fin n → ℝ, StrictAnti z ∧
      ∀ i, x i.succ < z i ∧ z i < x i.castSucc ∧ p.eval (z i) = 0 := by
  classical
  have h (i : Fin n) := exists_root_between_opposite_signs p
    (hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    (by simpa only [mul_comm] using hs i)
  choose z hleft hright hzero using h
  refine ⟨z, fun i j hij => ?_, fun i => ⟨hleft i,hright i,hzero i⟩⟩
  have hij' : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hij)
  exact (hright j).trans ((hx.antitone hij').trans_lt (hleft i))

noncomputable def cayleyValue (z : ℝ) : ℝ := (z-1)/(z+1)

theorem cayleyValue_negative {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : cayleyValue z < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr hz.2) (by linarith only [hz.1])

theorem cayleyValue_strictMonoOn : StrictMonoOn cayleyValue (Ioo (-1 : ℝ) 1) := by
  intro a ha b hb hab
  unfold cayleyValue
  apply (div_lt_div_iff₀ (by linarith only [ha.1]) (by linarith only [hb.1])).mpr
  nlinarith only [hab]

/-- Only the transport of the interior zeros is needed for the Cayley sign
certificate, so either polynomial may be rescaled. -/
theorem distinct_negative_roots_of_cayley_root_transport {p F : ℝ[X]} {n : ℕ}
    (hP : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hbound : ∀ i, x i ∈ Icc (-1 : ℝ) 1)
    (hs : ∀ i : Fin n, F.eval (x i.castSucc) * F.eval (x i.succ) < 0)
    (hcayley : ∀ z ∈ Ioo (-1 : ℝ) 1, F.eval z = 0 → p.eval (cayleyValue z) = 0) :
    DistinctNegativeRoots p n := by
  obtain ⟨z,hmono,hz⟩ := exists_roots_of_increasing_sign_grid F x hx hs
  have hzI (i : Fin n) : z i ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(hbound i.castSucc).1.trans_lt (hz i).1,(hz i).2.1.trans_le (hbound i.succ).2⟩
  have hm : StrictMono (fun i => cayleyValue (z i)) := fun i j hij =>
    cayleyValue_strictMonoOn (hzI i) (hzI j) (hmono hij)
  exact distinct_negative_roots_of_injection hP hdegree _ hm.injective
    (fun i => cayleyValue_negative (hzI i)) (fun i => hcayley _ (hzI i) (hz i).2.2)

/-- Transfer an ordered sign certificate in the Cayley coordinate to a full
set of distinct negative roots of the original polynomial. -/
theorem distinct_negative_roots_of_cayley_signs {p F : ℝ[X]} {n : ℕ}
    (hP : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hbound : ∀ i, x i ∈ Icc (-1 : ℝ) 1)
    (hs : ∀ i : Fin n, F.eval (x i.castSucc) * F.eval (x i.succ) < 0)
    (hcayley : ∀ z ∈ Ioo (-1 : ℝ) 1, F.eval z = (1+z)^n * p.eval (cayleyValue z)) :
    DistinctNegativeRoots p n := by
  apply distinct_negative_roots_of_cayley_root_transport hP hdegree x hx hbound hs
  intro z hz hroot
  rw [hcayley z hz] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero _ (by linarith only [hz.1]))

/-- Coefficient palindrome around a prescribed degree yields reciprocal
evaluation, including the case of a smaller actual degree. -/
theorem reciprocal_eval_of_palindrome {p : ℝ[X]} {n : ℕ} (hdegree : p.natDegree ≤ n)
    (hpal : ∀ i ≤ n, p.coeff i = p.coeff (n-i)) {x : ℝ} (hx : x ≠ 0) :
    p.eval x⁻¹ * x^n = p.eval x := by
  have href : p.reflect n = p := by
    ext i
    rw [coeff_reflect]
    by_cases hi : i ≤ n
    · rw [revAt_le hi]
      exact (hpal i hi).symm
    · rw [revAt_eq_self_of_lt (lt_of_not_ge hi)]
  let _ : Invertible x := invertibleOfNonzero hx
  simpa only [href, eval₂_id, invOf_eq_inv] using
    eval₂_reflect_mul_pow (RingHom.id ℝ) x n p hdegree

private theorem adjacent_alternating_product (i : ℕ) {a b : ℝ}
    (ha : 0 < (-1 : ℝ)^i*a) (hb : 0 < (-1 : ℝ)^(i+1)*b) : a*b < 0 := by
  have hsign : (-1 : ℝ)^i * (-1 : ℝ)^(i+1) = -1 := by
    rw [pow_succ]
    calc
      _ = (((-1 : ℝ)^i) * (-1)^i) * (-1) := by ring
      _ = _ := by rw [← mul_pow]; simp
  have hprod : 0 < ((-1 : ℝ)^i * (-1 : ℝ)^(i+1)) * (a*b) := by
    calc
      0 < ((-1 : ℝ)^i*a)*((-1)^(i+1)*b) := mul_pos ha hb
      _ = _ := by ring
  rw [hsign,neg_one_mul] at hprod
  exact neg_pos.mp hprod

/-- A decreasing sign grid in `(-1,0]` gives half of the roots. Reflection
gives the other half and, in odd degree, the root at `-1`. -/
theorem distinct_negative_roots_of_reciprocal_sign_grid {p : ℝ[X]} {n : ℕ}
    (hP : p ≠ 0) (hdegree : p.natDegree ≤ n) (hpal : ∀ i ≤ n, p.coeff i = p.coeff (n-i))
    (x : Fin (n/2+1) → ℝ) (hx : StrictAnti x) (hbound : ∀ i, x i ∈ Ioc (-1 : ℝ) 0)
    (hs : ∀ i : Fin (n/2), p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    DistinctNegativeRoots p n := by
  classical
  obtain ⟨z,hanti,hz⟩ := exists_roots_of_decreasing_sign_grid p x hx hs
  let s : Finset ℝ := Finset.univ.image z
  let t : Finset ℝ := s.image (fun y => y⁻¹)
  let u : Finset ℝ := if n%2=1 then {-1} else ∅
  have hscard : s.card = n/2 := by
    dsimp only [s]
    rw [card_image_of_injective _ hanti.injective, card_univ, Fintype.card_fin]
  have htc : t.card = s.card := card_image_of_injective s inv_injective
  have huc : u.card = n%2 := by
    by_cases hn : n%2=1
    · simp [u,hn]
    · have h0 : n%2=0 := by omega
      simp [u,h0]
  have hsregion (y : ℝ) (hy : y ∈ s) : -1 < y ∧ y < 0 ∧ p.eval y = 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(hbound i.succ).1.trans (hz i).1, (hz i).2.1.trans_le (hbound i.castSucc).2, (hz i).2.2⟩
  have htregion (y : ℝ) (hy : y ∈ t) : y < -1 ∧ p.eval y = 0 := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hlo,hhi,hroot⟩ := hsregion w hw
    have htone := (inv_lt_inv_of_neg hhi (by norm_num : (-1 : ℝ) < 0)).mpr hlo
    have he := reciprocal_eval_of_palindrome hdegree hpal hhi.ne
    rw [hroot] at he
    exact ⟨by simpa using htone, (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hhi.ne)⟩
  have huregion (y : ℝ) (hy : y ∈ u) : y = -1 ∧ p.eval y = 0 := by
    by_cases hn : n%2=1
    · have hy' : y = -1 := by simpa [u,hn] using hy
      subst y
      have he := reciprocal_eval_of_palindrome hdegree hpal (by norm_num : (-1 : ℝ) ≠ 0)
      rw [show (-1 : ℝ)⁻¹ = -1 by norm_num, (Nat.odd_iff.mpr hn).neg_one_pow] at he
      exact ⟨rfl,by linarith only [he]⟩
    · simp [u,hn] at hy
  have hst : Disjoint s t := Finset.disjoint_left.mpr fun y hys hyt => by
    exact (lt_asymm (hsregion y hys).1 (htregion y hyt).1)
  have hsu : Disjoint s u := Finset.disjoint_left.mpr fun y hys hyu => by
    exact (ne_of_gt (hsregion y hys).1) (huregion y hyu).1
  have htu : Disjoint t u := Finset.disjoint_left.mpr fun y hyt hyu => by
    exact (ne_of_lt (htregion y hyt).1) (huregion y hyu).1
  refine distinct_negative_roots_of_finset hP hdegree (s∪t∪u) ?_ ?_ ?_
  · rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hsu,htu⟩),
      card_union_of_disjoint hst, htc, hscard, huc]
    omega
  · intro y hy
    rcases Finset.mem_union.mp hy with hst'|hu
    · rcases Finset.mem_union.mp hst' with hs'|ht'
      · exact (hsregion y hs').2.1
      · exact (htregion y ht').1.trans (by norm_num)
    · rw [(huregion y hu).1]
      norm_num
  · intro y hy
    rcases Finset.mem_union.mp hy with hst'|hu
    · rcases Finset.mem_union.mp hst' with hs'|ht'
      · exact (hsregion y hs').2.2
      · exact (htregion y ht').2
    · exact (huregion y hu).2

/-- List form of the finite sign certificate, with the positive test at zero
kept separately from the strictly negative rational test points. -/
theorem distinct_negative_roots_of_list_alternating {p : ℝ[X]} {n : ℕ}
    (points : List ℝ) (hdegree : p.natDegree ≤ n)
    (hpal : ∀ i ≤ n, p.coeff i = p.coeff (n-i)) (hP0 : 0 < p.eval 0)
    (hlen : points.length = n/2) (hchain : (0::points).IsChain (· > ·))
    (hbound : ∀ x ∈ points, -1 < x)
    (hs : ∀ i : Fin points.length, 0 < (-1:ℝ)^(i.val+1)*p.eval points[i]) :
    DistinctNegativeRoots p n := by
  have he : n/2+1 = (0::points).length := by simp [hlen]
  let x (i : Fin (n/2+1)) : ℝ := (0::points).get (Fin.cast he i)
  have hx : StrictAnti x := fun i j hij => hchain.pairwise.rel_get_of_lt ((Fin.cast_strictMono he) hij)
  have hzero : x 0 = 0 := rfl
  have hxSucc (i : Fin (n/2)) : x i.succ = points.get (Fin.cast hlen.symm i) := by
    unfold x
    rw [show Fin.cast he i.succ = ⟨i.val+1, by have := i.isLt; simp [hlen]⟩ from rfl,
      List.get_cons_succ]
    rfl
  have hxregion (i : Fin (n/2+1)) : x i ∈ Ioc (-1 : ℝ) 0 := by
    refine ⟨?_, hzero ▸ hx.antitone (Fin.zero_le i)⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hzero]
      norm_num
    · rw [hxSucc]
      exact hbound _ (List.get_mem _ _)
  have htests (i : Fin (n/2+1)) : 0 < (-1 : ℝ)^i.val*p.eval (x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [hzero,Fin.val_zero,pow_zero,one_mul] using hP0
    · rw [hxSucc]
      exact hs (Fin.cast hlen.symm j)
  have hP : p ≠ 0 := fun hp => by simp [hp] at hP0
  exact distinct_negative_roots_of_reciprocal_sign_grid hP hdegree hpal x hx hxregion (fun i =>
    adjacent_alternating_product i.val (htests i.castSucc) (htests i.succ))

#print axioms distinct_negative_roots_of_cayley_signs
#print axioms distinct_negative_roots_of_list_alternating

/-- The size-five descent quartic. Its two interior tests are rational, and
reciprocity supplies the two exterior roots. -/
theorem west5_quartic_distinct_negative_roots :
    DistinctNegativeRoots ((X : ℝ[X])^4 + C 10 * X^3 + C 20 * X^2 + C 10 * X + 1) 4 := by
  let p : ℝ[X] := X^4 + C 10 * X^3 + C 20 * X^2 + C 10 * X + 1
  have hdegree : p.natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : 1 ≠ i := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    have h4 : i ≠ 4 := by omega
    simp [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one, h0, h1, h2, h3, h4]
  have hpal (i : ℕ) (hi : i ≤ 4) : p.coeff i = p.coeff (4-i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  change DistinctNegativeRoots p 4
  let points : List ℝ := [(-1 : ℝ)/4,(-3 : ℝ)/4]
  have hP0 : 0 < p.eval 0 := by norm_num [p]
  have hlen : points.length = 4/2 := rfl
  have hchain : (0::points).IsChain (· > ·) := by norm_num [points,List.isChain_cons_cons]
  have hbound (x : ℝ) (hx : x ∈ points) : -1 < x := by
    dsimp [points] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> norm_num
  have hs (i : Fin points.length) : 0 < (-1 : ℝ)^(i.val+1)*p.eval points[i] := by
    dsimp [points] at i ⊢
    fin_cases i <;> norm_num [p]
  exact distinct_negative_roots_of_list_alternating points hdegree hpal hP0 hlen hchain hbound hs

#print axioms west5_quartic_distinct_negative_roots

end KiwiLean.Wave56_7
