import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.GroupTheory.CosetCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Instances.Real.Lemmas

/-! Polynomial lattice counts for integral polytopes. The proof partitions
the polytope into open lattice simplices by maximizing a fixed generic
linear objective on each barycentric fiber. For each simplex, the integer
parts of the homogeneous barycentric weights give a binomial coefficient,
and the remaining bounded fractional parts give a finite sum. -/
namespace KiwiLean.Wave3_7

open Set Finset
noncomputable section

private def linearBlend {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (v : I → V) : (I → ℝ) →ₗ[ℝ] V where
  toFun w := ∑ i, w i • v i
  map_add' _ _ := by simp [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [Pi.smul_apply, smul_sum, mul_smul]

private def positiveSupport {I : Type*} [Fintype I] (w : I → ℝ) : Finset I :=
  univ.filter fun i => 0 < w i

private theorem eq_zero_off_support {I : Type*} [Fintype I] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) {i : I} (hi : i ∉ positiveSupport w) : w i = 0 := by
  have hn := hi
  simp [positiveSupport] at hn
  exact (hn).antisymm (hw i)

private def supportInjective {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (B : (I → ℝ) →ₗ[ℝ] V) (s : Finset I) : Prop :=
  ∀ δ, (∀ i ∉ s, δ i = 0) → B δ = 0 → δ = 0

private theorem generic_objective {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (B : (I → ℝ) →ₗ[ℝ] V) :
    ∃ c : (I → ℝ) →ₗ[ℝ] ℝ, ∀ s, ¬ supportInjective B s →
      ∃ δ, (∀ i ∉ s, δ i = 0) ∧ B δ = 0 ∧ 0 < c δ := by
  classical
  let Bad := {s : Finset I // ¬ supportInjective B s}
  have hw (s : Bad) : ∃ δ, (∀ i ∉ s.val, δ i = 0) ∧ B δ = 0 ∧ δ ≠ 0 := by
    have hn := s.property
    unfold supportInjective at hn
    push Not at hn
    exact hn
  choose δ hδs hδB hδne using hw
  let p (s : Bad) := (linearBlend (δ s)).ker
  have hp (s : Bad) : p s ≠ ⊤ := by
    intro ht
    have hne : ∃ i, δ s i ≠ 0 := by
      by_contra! h
      exact hδne s (funext h)
    obtain ⟨i,hi⟩ := hne
    have hmem : (Pi.single i (1 : ℝ)) ∈ p s := by rw [ht]; exact Submodule.mem_top
    have hz : linearBlend (δ s) (Pi.single i 1) = 0 := hmem
    exact hi (by simpa [linearBlend, Pi.single_apply] using hz)
  have hc : ∃ v : I → ℝ, ∀ s : Bad, v ∉ p s := by
    by_contra! hn
    have hU : (⋃ s : Bad, (p s : Set (I → ℝ))) = Set.univ := by
      ext v
      simpa using hn v
    obtain ⟨s,hs⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hU
    exact hp s hs
  obtain ⟨v,hv⟩ := hc
  refine ⟨linearBlend v, fun s hs => ?_⟩
  let k : Bad := ⟨s,hs⟩
  have hn : linearBlend v (δ k) ≠ 0 := by
    intro he
    apply hv k
    change linearBlend (δ k) v = 0
    simpa only [linearBlend, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_comm] using he
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨-δ k, fun i hi => by simp [hδs k i hi], by simp [hδB k], by simpa using h⟩
  · exact ⟨δ k,hδs k,hδB k,h⟩

private theorem nonnegative_perturbation {I : Type*} [Fintype I] [Nonempty I]
    {w δ : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hδ : ∀ i, w i = 0 → 0 ≤ δ i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 ≤ w i + ε * δ i := by
  classical
  let r (i : I) := if 0 < w i then w i / (1 + |δ i|) else 1
  have den (i : I) : 0 < 1 + |δ i| := by positivity
  have hr (i : I) : 0 < r i := by
    unfold r
    split_ifs with h
    · exact div_pos h (den i)
    · norm_num
  obtain ⟨i,-,hi⟩ := Finset.exists_min_image univ r univ_nonempty
  refine ⟨r i,hr i,fun j => ?_⟩
  by_cases hj : 0 < w j
  · have hb := hi j (mem_univ j)
    change r i ≤ (if 0 < w j then w j / (1+|δ j|) else 1) at hb
    rw [ite_eq_left hj,le_div_iff₀ (den j)] at hb
    have hm := mul_le_mul_of_nonneg_left (neg_abs_le (δ j)) (hr i).le
    nlinarith only [hb,hm,hr i]
  · exact add_nonneg (hw j) (mul_nonneg (hr i).le (hδ j ((le_of_not_gt hj).antisymm (hw j))))

private def weights (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem compact_weights (I : Type*) [Fintype I] : IsCompact (weights I) := by
  classical
  refine IsCompact.of_isClosed_subset (s := Icc 0 1) isCompact_Icc ?_ ?_
  · have he : weights I = (⋂ i : I, {w : I → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w
      simp [weights]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro w hw
    refine ⟨hw.1,fun i => ?_⟩
    change w i ≤ (1 : ℝ)
    rw [← hw.2]
    exact single_le_sum (f := w) (fun j _ => hw.1 j) (mem_univ i)

private def fiber {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (B : (I → ℝ) →ₗ[ℝ] V) (z : V) :=
  weights I ∩ B ⁻¹' {z}

section
variable {I V : Type*} [Fintype I] [Nonempty I] [AddCommGroup V] [Module ℝ V]
    (B : (I → ℝ) →ₗ[ℝ] V)
    (hsum : ∀ δ, B δ = 0 → ∑ i, δ i = 0)
    (c : (I → ℝ) →ₗ[ℝ] ℝ)

include hsum

private theorem add_perturbation {w δ : I → ℝ} (hw : w ∈ weights I)
    (hδ : B δ = 0) (hnδ : ∀ i, w i = 0 → 0 ≤ δ i) :
    ∃ ε : ℝ, 0 < ε ∧ w + ε • δ ∈ fiber B (B w) := by
  obtain ⟨ε,hε,hn⟩ := nonnegative_perturbation hw.1 hnδ
  refine ⟨ε,hε,⟨hn,?_⟩,?_⟩
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hsum _ hδ, mul_zero, add_zero] using hw.2
  · simp [hδ]

private theorem optimal_support_injective
    (hg : ∀ s, ¬ supportInjective B s → ∃ δ, (∀ i ∉ s, δ i = 0) ∧ B δ = 0 ∧ 0 < c δ)
    {w : I → ℝ} (hw : w ∈ weights I) (hopt : IsMaxOn c (fiber B (B w)) w) :
    supportInjective B (positiveSupport w) := by
  by_contra! hn
  obtain ⟨δ,hδs,hδB,hδc⟩ := hg _ hn
  have hnδ (i : I) (hi : w i = 0) : 0 ≤ δ i := by
    rw [hδs i (by simp [positiveSupport,hi])]
  obtain ⟨ε,hε,hpoint⟩ := add_perturbation B hsum hw hδB hnδ
  have h := hopt hpoint
  change c (w + ε • δ) ≤ c w at h
  simp only [map_add, map_smul, smul_eq_mul] at h
  linarith [mul_pos hε hδc]

private theorem same_support_optimal {w v : I → ℝ}
    (hw : w ∈ weights I) (hv : v ∈ weights I)
    (hopt : IsMaxOn c (fiber B (B w)) w)
    (hs : positiveSupport w = positiveSupport v) :
    IsMaxOn c (fiber B (B v)) v := by
  intro u hu
  change c u ≤ c v
  by_contra! hc
  have hB : B (u-v) = 0 := by
    have h := hu.2
    change B u = B v at h
    rw [map_sub,h,sub_self]
  have hδ (i : I) (hi : w i = 0) : 0 ≤ (u-v) i := by
    have hn : i ∉ positiveSupport v := by rw [← hs]; simp [positiveSupport,hi]
    simpa only [Pi.sub_apply,eq_zero_off_support hv.1 hn,sub_zero] using hu.1.1 i
  obtain ⟨ε,hε,hpoint⟩ := add_perturbation B hsum hw hB hδ
  have h := hopt hpoint
  change c (w + ε • (u-v)) ≤ c w at h
  simp only [map_add, map_smul, map_sub, smul_eq_mul] at h
  linarith [mul_pos hε (sub_pos.mpr hc)]

private theorem unique_optimal
    (hg : ∀ s, ¬ supportInjective B s → ∃ δ, (∀ i ∉ s, δ i = 0) ∧ B δ = 0 ∧ 0 < c δ)
    {w v : I → ℝ} (hw : w ∈ weights I) (hv : v ∈ weights I)
    (hw' : IsMaxOn c (fiber B (B w)) w) (hv' : IsMaxOn c (fiber B (B v)) v)
    (hB : B w = B v) : w = v := by
  rw [← hB] at hv'
  have he : c w = c v := by
    exact (hv' ⟨hw,rfl⟩).antisymm (hw' ⟨hv,hB.symm⟩)
  let m := (2 : ℝ)⁻¹ • (w+v)
  have hm : m ∈ weights I := by
    refine ⟨fun i => ?_,?_⟩
    · change 0 ≤ (2 : ℝ)⁻¹ * (w i + v i)
      positivity [hw.1 i, hv.1 i]
    · norm_num [m, ← mul_sum, sum_add_distrib,hw.2,hv.2]
  have hmB : B m = B w := by simp [m, ← hB, ← two_smul ℝ, smul_smul]
  have hmc : c m = c w := by simp [m, ← he, ← two_smul ℝ]
  have hmopt : IsMaxOn c (fiber B (B m)) m := by
    intro u hu
    rw [hmc]
    exact hw' (hmB ▸ hu)
  have hI := optimal_support_injective B hsum c hg hm hmopt
  apply sub_eq_zero.mp
  apply hI (w-v) _ (by rw [map_sub,hB,sub_self])
  intro i hi
  change w i - v i = 0
  have h0 := eq_zero_off_support hm.1 hi
  change (2 : ℝ)⁻¹ * (w i + v i) = 0 at h0
  linarith [hw.1 i,hv.1 i]

end

/-- The selected positive supports partition the image of the standard simplex.
On each support the homogeneous coordinate map is injective. -/
private theorem selected_supports {I V : Type*}
    [Fintype I] [Nonempty I] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [T1Space V]
    (B : (I → ℝ) →ₗ[ℝ] V) (hB : Continuous B)
    (hsum : ∀ δ, B δ = 0 → ∑ i, δ i = 0) :
    ∃ S : Finset (Finset I),
      (∀ s ∈ S, s.Nonempty ∧ supportInjective B s) ∧
      (∀ w ∈ weights I, ∃ v ∈ weights I, B v = B w ∧ positiveSupport v ∈ S) ∧
      (∀ w ∈ weights I, ∀ v ∈ weights I,
        positiveSupport w ∈ S → positiveSupport v ∈ S → B w = B v → w = v) := by
  classical
  obtain ⟨c,hc⟩ := generic_objective B
  let Accept (s : Finset I) := ∃ w ∈ weights I, positiveSupport w = s ∧ IsMaxOn c (fiber B (B w)) w
  let S := univ.filter Accept
  have membership (s : Finset I) : s ∈ S ↔ Accept s := by simp [S]
  have hccont : Continuous c := by
    have he (w : I → ℝ) : c w = ∑ i, w i * c (Pi.single i 1) := by
      have hw : w = ∑ i, w i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply, Finset.sum_apply]
      calc
        _ = c (∑ i, w i • Pi.single i (1 : ℝ)) := congrArg c hw
        _ = _ := by simp
    rw [show (c : (I → ℝ) → ℝ) = fun w => ∑ i, w i * c (Pi.single i 1) from funext he]
    fun_prop
  refine ⟨S,?_,?_,?_⟩
  · intro s hs
    obtain ⟨w,hw,rfl,hopt⟩ := (membership s).mp hs
    refine ⟨?_,optimal_support_injective B hsum c hc hw hopt⟩
    by_contra! h
    have hz (i : I) : w i = 0 := eq_zero_off_support hw.1 (by simp [h])
    simpa [hz] using hw.2
  · intro w hw
    have hcompact : IsCompact (fiber B (B w)) :=
      (compact_weights I).inter_right (isClosed_singleton.preimage hB)
    obtain ⟨v,hv,hmax⟩ := hcompact.exists_isMaxOn ⟨w,hw,rfl⟩ hccont.continuousOn
    have he : B v = B w := hv.2
    exact ⟨v,hv.1,he,(membership _).mpr ⟨v,hv.1,rfl,by rw [he]; exact hmax⟩⟩
  · intro w hw v hv hws hvs he
    obtain ⟨w',hw',hww',hwopt⟩ := (membership _).mp hws
    obtain ⟨v',hv',hvv',hvopt⟩ := (membership _).mp hvs
    exact unique_optimal B hsum c hc hw hv (same_support_optimal B hsum c hw' hw hwopt hww')
      (same_support_optimal B hsum c hv' hv hvopt hvv') he

section Counts
variable {I J : Type*} [Fintype I] (v : I → J → ℤ)

/-- Interpret an integer lattice point in real coordinates. -/
def castPoint (z : J → ℤ) : J → ℝ := fun j => z j

private theorem castPoint_injective : Function.Injective (castPoint (J := J)) := by
  intro z y h
  funext j
  have he : (z j : ℝ) = (y j : ℝ) := congrFun h j
  exact_mod_cast he

private def homogeneous : (I → ℝ) →ₗ[ℝ] (ℝ × (J → ℝ)) :=
  linearBlend fun i => (1,castPoint (v i))

private theorem homogeneous_apply (w : I → ℝ) :
    homogeneous v w = (∑ i, w i, fun j => ∑ i, w i * (v i j : ℝ)) := by
  apply Prod.ext
  · simp [homogeneous,linearBlend,Prod.fst_sum]
  · funext j
    simp [homogeneous,linearBlend,Prod.snd_sum,Finset.sum_apply,castPoint]

private theorem continuous_homogeneous : Continuous (homogeneous v) := by
  rw [show (homogeneous v : (I → ℝ) → ℝ × (J → ℝ)) = _ from funext (homogeneous_apply v)]
  fun_prop

private theorem homogeneous_natural (q : I → ℕ) :
    homogeneous v (fun i => (q i : ℝ)) =
      (↑(∑ i, q i),castPoint (fun j => ∑ i, q i • v i j)) := by
  rw [homogeneous_apply]
  apply Prod.ext
  · simp
  · funext j
    simp [castPoint, Int.cast_sum]

private def OpenWeights (k : ℕ) := {w : I → ℝ // (∀ i, 0 < w i) ∧
  ∃ z : J → ℤ, homogeneous v w = ((k : ℝ),castPoint z)}

private def FractionalWeights := {w : I → ℝ // (∀ i, w i ∈ Set.Ioc (0 : ℝ) 1) ∧
  ∃ (h : ℕ) (z : J → ℤ), homogeneous v w = ((h : ℝ),castPoint z)}

private def fractionHeight (r : FractionalWeights v) := Classical.choose r.property.2
private def fractionPoint (r : FractionalWeights v) :=
  Classical.choose (Classical.choose_spec r.property.2)

private theorem fraction_equation (r : FractionalWeights v) :
    homogeneous v r.val = ((fractionHeight v r : ℝ),castPoint (fractionPoint v r)) :=
  Classical.choose_spec (Classical.choose_spec r.property.2)

private theorem fraction_height_unique (r : FractionalWeights v) (h : ℕ) (z : J → ℤ)
    (he : homogeneous v r.val = ((h : ℝ),castPoint z)) :
    fractionHeight v r = h := by
  have hr : (fractionHeight v r : ℝ) = (h : ℝ) :=
    congrArg Prod.fst ((fraction_equation v r).symm.trans he)
  exact_mod_cast hr

private theorem fraction_height_bounds [Nonempty I] (r : FractionalWeights v) :
    0 < fractionHeight v r ∧ fractionHeight v r ≤ Fintype.card I := by
  have he := congrArg Prod.fst (fraction_equation v r)
  rw [homogeneous_apply] at he
  change ∑ i, r.val i = (fractionHeight v r : ℝ) at he
  constructor
  · have hpos : 0 < (fractionHeight v r : ℝ) := he ▸
      sum_pos (fun i _ => (r.property.1 i).1) univ_nonempty
    exact_mod_cast hpos
  · have hb := sum_le_sum (s := (Finset.univ : Finset I))
      (g := fun _ => (1 : ℝ)) (fun i _ => (r.property.1 i).2)
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,he] at hb
    exact_mod_cast hb

private theorem fraction_finite [Fintype J]
    (hinj : Function.Injective (homogeneous v)) : Finite (FractionalWeights v) := by
  classical
  let M (j : J) : ℤ := ∑ i, |v i j|
  let f (r : FractionalWeights v) :
      Fin (Fintype.card I + 1) × (Π j, Set.Icc (-(M j)) (M j)) := by
    refine ⟨⟨fractionHeight v r,?_⟩,fun j => ⟨fractionPoint v r j,?_⟩⟩
    · have h := congrArg Prod.fst (fraction_equation v r)
      rw [homogeneous_apply] at h
      change ∑ i, r.val i = (fractionHeight v r : ℝ) at h
      have hb := sum_le_sum (s := (Finset.univ : Finset I))
        (g := fun _ => (1 : ℝ)) (fun i _ => (r.property.1 i).2)
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,h] at hb
      exact Nat.lt_succ_of_le (by exact_mod_cast hb)
    · have h := congrFun (congrArg Prod.snd (fraction_equation v r)) j
      rw [homogeneous_apply] at h
      change ∑ i, r.val i * (v i j : ℝ) = _ at h
      have hb : |(fractionPoint v r j : ℝ)| ≤ (M j : ℝ) := calc
        _ = |∑ i, r.val i * (v i j : ℝ)| := by rw [h]; rfl
        _ ≤ ∑ i, |r.val i * (v i j : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          simp only [M,Int.cast_sum,Int.cast_abs,abs_mul]
          apply sum_le_sum
          intro i _
          rw [abs_of_pos (r.property.1 i).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (r.property.1 i).2
      exact abs_le.mp (by exact_mod_cast hb)
  let (j : J) : Finite (Set.Icc (-(M j)) (M j)) := (Set.finite_Icc _ _).to_subtype
  apply Finite.of_injective f
  intro r s hh
  have h₁ := congrArg (fun z => z.1.val) hh
  have h₂ : fractionPoint v r = fractionPoint v s := by
    funext j
    exact congrArg (fun z => (z.2 j).val) hh
  apply Subtype.ext
  apply hinj
  rw [fraction_equation,fraction_equation]
  change fractionHeight v r = fractionHeight v s at h₁
  rw [h₁,h₂]

private def IntegerWeights (h k : ℕ) := {q : I → ℕ // h + ∑ i, q i = k}
  -- Membership depends on I through the index set of the sum.

private theorem integerWeights_count [Nonempty I] (h k : ℕ) (hk : 0 < k)
    (hh : h ≤ Fintype.card I) :
    (Nat.card (IntegerWeights (I := I) h k) : ℚ) =
      (Polynomial.preHilbertPoly ℚ (Fintype.card I - 1) h).eval (k : ℚ) := by
  classical
  have hI : 0 < Fintype.card I := Fintype.card_pos
  rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ _ (by omega)]
  by_cases hle : h ≤ k
  · let e : IntegerWeights (I := I) h k ≃ {q : I → ℕ // ∑ i, q i = k-h} :=
      Equiv.subtypeEquivRight (fun q => by omega)
    rw [Nat.card_congr (e.trans (Sym.equivNatSumOfFintype I (k-h)).symm),
      Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
    rw [show Fintype.card I + (k-h) - 1 = k + (Fintype.card I - 1) - h by omega,
      Nat.choose_symm_of_eq_add (by omega : k + (Fintype.card I - 1) - h =
        (Fintype.card I - 1) + (k-h))]
  · have : IsEmpty (IntegerWeights (I := I) h k) :=
      ⟨fun q => by have := q.property; omega⟩
    rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private instance integerWeightsFinite (h k : ℕ) : Finite (IntegerWeights (I := I) h k) := by
  classical
  let f (q : IntegerWeights (I := I) h k) (i : I) : Fin (k+1) :=
    ⟨q.val i, by
      have hb := single_le_sum (f := q.val) (fun j _ => Nat.zero_le _) (mem_univ i)
      have := q.property
      omega⟩
  apply Finite.of_injective f
  intro q u he
  exact Subtype.ext (funext fun i => congrArg (fun z => (z i).val) he)

private def joinWeights (k : ℕ) :
    (Σ r : FractionalWeights v, IntegerWeights (I := I) (fractionHeight v r) k) → OpenWeights v k :=
  fun ⟨r,q⟩ => ⟨r.val + fun i => (q.val i : ℝ), by
    refine ⟨fun i => add_pos_of_pos_of_nonneg (r.property.1 i).1 (Nat.cast_nonneg _),?_⟩
    refine ⟨fractionPoint v r + fun j => ∑ i, q.val i • v i j,?_⟩
    rw [map_add,fraction_equation,homogeneous_natural]
    apply Prod.ext
    · change (fractionHeight v r : ℝ) + (↑(∑ i, q.val i) : ℝ) = (k : ℝ)
      exact_mod_cast q.property
    · funext j
      simp [castPoint]⟩

private theorem joinWeights_bijective (k : ℕ) : Function.Bijective (joinWeights v k) := by
  constructor
  · rintro ⟨r,q⟩ ⟨s,u⟩ he
    have hh := congrArg Subtype.val he
    have hc (t : FractionalWeights v) (n : ℕ) (i : I) :
        ⌈t.val i + (n : ℝ)⌉₊ = 1+n := by
      rw [Nat.ceil_add_natCast (t.property.1 i).1.le]
      congr 1
      exact (Nat.ceil_eq_iff (a := t.val i) Nat.one_ne_zero).2 (by simpa using t.property.1 i)
    have hqu : q.val = u.val := by
      funext i
      have hs := congrArg (fun w : I → ℝ => ⌈w i⌉₊) hh
      change ⌈r.val i + (q.val i : ℝ)⌉₊ = ⌈s.val i + (u.val i : ℝ)⌉₊ at hs
      rw [hc,hc] at hs
      omega
    have hrs : r = s := by
      apply Subtype.ext
      funext i
      have hs := congrFun hh i
      change r.val i + (q.val i : ℝ) = s.val i + (u.val i : ℝ) at hs
      rw [hqu] at hs
      linarith
    subst s
    exact congrArg (Sigma.mk r) (Subtype.ext hqu)
  · intro w
    let q (i : I) := ⌈w.val i⌉₊ - 1
    let ρ (i : I) := w.val i - (q i : ℝ)
    have hρ (i : I) : ρ i ∈ Set.Ioc (0 : ℝ) 1 := by
      have hq : (q i : ℝ) = (⌈w.val i⌉₊ : ℝ) - 1 :=
        by simpa [q] using Nat.cast_sub (R := ℝ) (Nat.one_le_ceil_iff.mpr (w.property.1 i))
      exact ⟨by linarith [Nat.ceil_lt_add_one (w.property.1 i).le],
        by linarith [Nat.le_ceil (w.val i)]⟩
    obtain ⟨z,hz⟩ := w.property.2
    have hs : ∑ i, q i ≤ k := by
      have hsum := congrArg Prod.fst hz
      rw [homogeneous_apply] at hsum
      change ∑ i, w.val i = (k : ℝ) at hsum
      have hh := sum_nonneg (s := (Finset.univ : Finset I)) (fun i _ => (hρ i).1.le)
      simp only [ρ,sum_sub_distrib,hsum,← Nat.cast_sum] at hh
      exact_mod_cast (sub_nonneg.mp hh)
    let z' : J → ℤ := z - fun j => ∑ i, q i • v i j
    have he : homogeneous v ρ = ((↑(k - ∑ i, q i) : ℝ),castPoint z') := by
      change homogeneous v (w.val - fun i => (q i : ℝ)) = _
      rw [map_sub,hz,homogeneous_natural]
      apply Prod.ext
      · change (k : ℝ) - (↑(∑ i, q i) : ℝ) = _
        rw [Nat.cast_sub hs]
      · funext j
        simp [z',castPoint]
    let r : FractionalWeights v := ⟨ρ,hρ,_,z',he⟩
    have hr : fractionHeight v r = k - ∑ i, q i := fraction_height_unique v r _ z' he
    let w' : Σ r : FractionalWeights v, IntegerWeights (I := I) (fractionHeight v r) k :=
      ⟨r,⟨q,by rw [hr]; omega⟩⟩
    refine ⟨w',Subtype.ext (funext fun i => ?_)⟩
    change ρ i + (q i : ℝ) = w.val i
    dsimp [ρ]
    ring

private theorem open_weights_count [Nonempty I] [Fintype J] (hinj : Function.Injective (homogeneous v)) :
    ∃ B : Polynomial ℚ, ∀ k : ℕ, 0 < k → (Nat.card (OpenWeights v k) : ℚ) = B.eval (k : ℚ) := by
  classical
  have := fraction_finite v hinj
  let := Fintype.ofFinite (FractionalWeights v)
  -- A fractional remainder has bounded integral height and bounded integral coordinates.
  refine ⟨∑ r : FractionalWeights v,
    Polynomial.preHilbertPoly ℚ (Fintype.card I-1) (fractionHeight v r),?_⟩
  intro k hk
  let (r : FractionalWeights v) := Fintype.ofFinite (IntegerWeights (I := I) (fractionHeight v r) k)
  rw [Nat.card_congr (Equiv.ofBijective _ (joinWeights_bijective v k)).symm,
    Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum,Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro r _
  rw [← Nat.card_eq_fintype_card, integerWeights_count _ _ hk (fraction_height_bounds v r).2]

/-- Lattice points of the positive k-dilate, represented by their integer coordinates. -/
def dilatedLattice (k : ℕ) (P : Set (J → ℝ)) : Set (J → ℤ) :=
  {z | (k : ℝ)⁻¹ • castPoint z ∈ P}

private theorem hull_iff_weights (x : J → ℝ) :
    x ∈ convexHull ℝ (Set.range fun i => castPoint (v i)) ↔
      ∃ w ∈ weights I, homogeneous v w = (1,x) := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s,w,hw₀,hw₁,hw⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hw
    let W := (s : Set I).indicator w
    have hW : W ∈ weights I := by
      refine ⟨fun i => ?_,?_⟩
      · by_cases hi : i ∈ s
        · simpa [W,hi] using hw₀ i hi
        · simp [W,hi]
      · simpa [W,Finset.sum_indicator_subset _ s.subset_univ] using hw₁
    refine ⟨W,hW,Prod.ext (by rw [homogeneous_apply]; exact hW.2) ?_⟩
    funext j
    rw [homogeneous_apply]
    have hj := congrFun hw j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,castPoint] at hj
    change ∑ i, W i * (v i j : ℝ) = x j
    have he (i : I) : W i * (v i j : ℝ) = (s : Set I).indicator (fun i => w i * (v i j : ℝ)) i := by
      by_cases hi : i ∈ s <;> simp [W,hi]
    simpa [he,Finset.sum_indicator_subset _ s.subset_univ] using hj
  · rintro ⟨w,hw,hb⟩
    refine ⟨Finset.univ,w,fun i _ => hw.1 i,hw.2,?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw.2]
    funext j
    have hj := congrFun (congrArg Prod.snd hb) j
    rw [homogeneous_apply] at hj
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,castPoint] using hj

private def extendWeights (s : Finset I) (w : s → ℝ) (i : I) : ℝ := by
  classical
  exact if h : i ∈ s then w ⟨i,h⟩ else 0

omit [Fintype I] in
private theorem extend_in (s : Finset I) (w : s → ℝ) (i : s) :
    extendWeights s w i.val = w i := by
  classical
  simp [extendWeights,i.property]

omit [Fintype I] in
private theorem extend_out (s : Finset I) (w : s → ℝ) (i : I) (hi : i ∉ s) :
    extendWeights s w i = 0 := by
  classical
  simp [extendWeights,hi]

private theorem homogeneous_extend (s : Finset I) (w : s → ℝ) :
    homogeneous v (extendWeights s w) = homogeneous (fun i : s => v i.val) w := by
  classical
  rw [homogeneous_apply,homogeneous_apply]
  apply Prod.ext
  · change ∑ i, extendWeights s w i = ∑ i : s, w i
    rw [Finset.univ_eq_attach,Finset.sum_attach_eq_sum_dite]
    rfl
  · funext j
    change ∑ i, extendWeights s w i * (v i j : ℝ) =
      ∑ i : s, w i * (v i.val j : ℝ)
    rw [Finset.univ_eq_attach,Finset.sum_attach_eq_sum_dite]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [extendWeights,hi]

private theorem face_injective {s : Finset I} (h : supportInjective (homogeneous v) s) :
    Function.Injective (homogeneous (fun i : s => v i.val)) := by
  intro w u he
  rw [← homogeneous_extend,← homogeneous_extend] at he
  have he' : extendWeights s w = extendWeights s u := by
    apply sub_eq_zero.mp
    apply h (extendWeights s w - extendWeights s u) _ (by rw [map_sub,he,sub_self])
    intro i hi
    simp [Pi.sub_apply,extend_out,hi]
  funext i
  simpa only [extend_in] using congrFun he' i.val

private theorem finite_open_weights [Fintype J] {s : Finset I}
    (hinj : supportInjective (homogeneous v) s) (k : ℕ) :
    Finite (OpenWeights (fun i : s => v i.val) k) := by
  have := fraction_finite _ (face_injective v hinj)
  exact Finite.of_equiv _ (Equiv.ofBijective _ (joinWeights_bijective _ k))

private theorem normalize_face {s : Finset I} {k : ℕ} (hk : 0 < k)
    (w : OpenWeights (fun i : s => v i.val) k) {z : J → ℤ}
    (hz : homogeneous (fun i : s => v i.val) w.val = ((k : ℝ),castPoint z)) :
    let W := (k : ℝ)⁻¹ • extendWeights s w.val
    W ∈ weights I ∧ positiveSupport W = s ∧ homogeneous v W = (1,(k : ℝ)⁻¹ • castPoint z) := by
  classical
  intro W
  have kp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm : homogeneous v W = (1, (k : ℝ)⁻¹ • castPoint z) := by
    dsimp [W]
    rw [map_smul,homogeneous_extend,hz]
    simp [kp.ne']
  have hp (i : I) (hi : i ∈ s) : 0 < W i :=
    mul_pos (inv_pos.mpr kp) (by simpa [extendWeights,hi] using w.property.1 ⟨i,hi⟩)
  have he (i : I) (hi : i ∉ s) : W i = 0 := by simp [W,extend_out,hi]
  refine ⟨⟨fun i => ?_,?_⟩,?_,hm⟩
  · by_cases hi : i ∈ s
    · exact (hp i hi).le
    · rw [he i hi]
  · have H := congrArg Prod.fst hm
    rw [homogeneous_apply] at H
    exact H
  · ext i
    by_cases hi : i ∈ s
    · simp [positiveSupport,hp i hi,hi]
    · simp [positiveSupport,he i hi,hi]

private def face_weight_equiv
    {S : Finset (Finset I)}
    (cover : ∀ w ∈ weights I, ∃ u ∈ weights I, homogeneous v u = homogeneous v w ∧ positiveSupport u ∈ S)
    (unique : ∀ w ∈ weights I, ∀ u ∈ weights I, positiveSupport w ∈ S →
      positiveSupport u ∈ S → homogeneous v w = homogeneous v u → w = u)
    {k : ℕ} (hk : 0 < k) :
    (Σ s : S, OpenWeights (fun i : s.val => v i.val) k) ≃
      dilatedLattice k (convexHull ℝ (Set.range fun i => castPoint (v i))) := by
  classical
  have kp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let f (sw : Σ s : S, OpenWeights (fun i : s.val => v i.val) k) :
      dilatedLattice k (convexHull ℝ (Set.range fun i => castPoint (v i))) := by
    obtain ⟨s,w⟩ := sw
    let z := Classical.choose w.property.2
    have hz := Classical.choose_spec w.property.2
    obtain ⟨hw,_,hB⟩ := normalize_face v hk w hz
    exact ⟨z,(hull_iff_weights v _).2 ⟨_,hw,hB⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨s,w⟩ ⟨t,u⟩ he
    have hz := Classical.choose_spec w.property.2
    have ht := Classical.choose_spec u.property.2
    obtain ⟨hwq,hwa,hwB⟩ := normalize_face v hk w hz
    obtain ⟨huq,hua,huB⟩ := normalize_face v hk u ht
    have hzu := congrArg Subtype.val he
    change Classical.choose w.property.2 = Classical.choose u.property.2 at hzu
    have hsS : positiveSupport ((k : ℝ)⁻¹ • extendWeights s.val w.val) ∈ S := by rw [hwa]; exact s.property
    have htS : positiveSupport ((k : ℝ)⁻¹ • extendWeights t.val u.val) ∈ S := by rw [hua]; exact t.property
    have hB := unique _ hwq _ huq hsS htS (by rw [hwB,huB,hzu])
    have hst : s = t := by
      apply Subtype.ext
      have hh := congrArg positiveSupport hB
      exact hwa.symm.trans (hh.trans hua)
    subst t
    apply congrArg (Sigma.mk s)
    apply Subtype.ext
    funext i
    have he' := congrFun hB i.val
    change (k : ℝ)⁻¹ * extendWeights s.val w.val i.val =
      (k : ℝ)⁻¹ * extendWeights s.val u.val i.val at he'
    simpa [extend_in,kp.ne'] using he'
  · intro z
    obtain ⟨w,hw,hB⟩ := (hull_iff_weights v _).1 z.property
    obtain ⟨u,hu,huB,huS⟩ := cover w hw
    let s : S := ⟨positiveSupport u,huS⟩
    let w' (i : s.val) := (k : ℝ) * u i.val
    have hex : extendWeights s.val w' = (k : ℝ) • u := by
      funext i
      by_cases hi : i ∈ s.val
      · simp [extendWeights,hi,w']
      · simp [extendWeights,hi,eq_zero_off_support hu.1 hi]
    have hw' : homogeneous (fun i : s.val => v i.val) w' = ((k : ℝ),castPoint z.val) := by
      rw [← homogeneous_extend,hex,map_smul,huB,hB]
      simp [smul_smul,kp.ne']
    let sw : Σ s : S, OpenWeights (fun i : s.val => v i.val) k :=
      ⟨s,⟨w',fun i => mul_pos kp (by simpa [s,positiveSupport] using i.property),z.val,hw'⟩⟩
    refine ⟨sw,Subtype.ext ?_⟩
    apply castPoint_injective
    have hh := Classical.choose_spec sw.2.property.2
    exact congrArg Prod.snd (hh.symm.trans hw')

/-- For every integral vertex configuration, the number of lattice points of
each positive integer dilate of its convex hull agrees with one rational
polynomial. This includes lower-dimensional hulls such as the cap base. -/
theorem integral_polytope_count [Fintype J] :
    ∃ B : Polynomial ℚ, ∀ k : ℕ, 0 < k →
      let X := dilatedLattice k (convexHull ℝ (Set.range fun i => castPoint (v i)))
      X.Finite ∧ (X.ncard : ℚ) = B.eval (k : ℚ) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he =>
    refine ⟨0,fun k _ => ?_⟩
    have hE : (Set.range fun i => castPoint (v i)) = ∅ := by
      ext z
      simp only [Set.mem_range,Set.mem_empty_iff_false,iff_false]
      rintro ⟨i,_⟩
      exact he.false i
    simp [hE,dilatedLattice]
  | inr ne =>
    have hsum (d : I → ℝ) (hd : homogeneous v d = 0) : ∑ i, d i = 0 := by
      have hh := congrArg Prod.fst hd
      rwa [homogeneous_apply] at hh
    obtain ⟨S,hS,hcover,hunique⟩ := selected_supports (homogeneous v) (continuous_homogeneous v) hsum
    have hpoly (s : S) : ∃ B : Polynomial ℚ, ∀ k : ℕ, 0 < k →
        (Nat.card (OpenWeights (fun i : s.val => v i.val) k) : ℚ) = B.eval (k : ℚ) := by
      have : Nonempty s.val := (hS s.val s.property).1.to_subtype
      exact open_weights_count _ (face_injective v (hS s.val s.property).2)
    choose Bs hBs using hpoly
    refine ⟨∑ s : S, Bs s,?_⟩
    intro k hk
    have (s : S) := finite_open_weights v (hS s.val s.property).2 k
    let (s : S) := Fintype.ofFinite (OpenWeights (fun i : s.val => v i.val) k)
    let e := face_weight_equiv v hcover hunique hk
    refine ⟨Finite.of_equiv _ e,?_⟩
    rw [← Nat.card_coe_set_eq,Nat.card_congr e.symm,Nat.card_eq_fintype_card,
      Fintype.card_sigma,Nat.cast_sum,Polynomial.eval_finsetSum]
    exact sum_congr rfl fun s _ => by rw [← Nat.card_eq_fintype_card,hBs s k hk]

/-- A polytope specified by a finite collection of integral vertices. -/
def IsIntegralPolytope (P : Set (J → ℝ)) : Prop :=
  ∃ V : Finset (J → ℤ), P = convexHull ℝ (castPoint '' (V : Set (J → ℤ)))

theorem IsIntegralPolytope.count [Fintype J] {P : Set (J → ℝ)} (hP : IsIntegralPolytope P) :
    ∃ B : Polynomial ℚ, ∀ k : ℕ, 0 < k →
      (dilatedLattice k P).Finite ∧ ((dilatedLattice k P).ncard : ℚ) = B.eval (k : ℚ) := by
  obtain ⟨V,rfl⟩ := hP
  have he : castPoint '' (V : Set (J → ℤ)) = Set.range fun i : V => castPoint i.val := by
    ext x
    exact ⟨fun ⟨u,hu,hx⟩ => ⟨⟨u,hu⟩,hx⟩,fun ⟨u,hu⟩ => ⟨u.val,u.property,hu⟩⟩
  rw [he]
  exact integral_polytope_count (fun i : V => i.val)

theorem IsIntegralPolytope.hull_union {P Q : Set (J → ℝ)} (hp : IsIntegralPolytope P)
    (hq : IsIntegralPolytope Q) : IsIntegralPolytope (convexHull ℝ (P ∪ Q)) := by
  classical
  obtain ⟨V,rfl⟩ := hp
  obtain ⟨W,rfl⟩ := hq
  refine ⟨V ∪ W,?_⟩
  rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right,
    Finset.coe_union,Set.image_union]

#print axioms IsIntegralPolytope.count
#print axioms integral_polytope_count

end Counts

end
end KiwiLean.Wave3_7
