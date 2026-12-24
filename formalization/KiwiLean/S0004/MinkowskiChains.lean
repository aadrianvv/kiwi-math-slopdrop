import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-! S0004, §2: Minkowski additivity of chain polytopes. We use an equivalent
obstacle-minimization proof valid for every finite nonnegative neighbor matrix.
This avoids strict concavity and a limiting argument at degenerate ceilings. -/
namespace KiwiLean.S0004

open scoped BigOperators Pointwise
open Set

variable {ι : Type*} [Fintype ι]

/-- The nonnegative weighted neighbor operator. For a concave chain, the
coefficients are the interpolation weights of the preceding and following node,
with absent endpoint values zero. -/
def neighbor (A : ι → ι → ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, A i j * z j

lemma neighbor_mono {A : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {z y : ι → ℝ} (h : ∀ j, z j ≤ y j) (i : ι) : neighbor A z i ≤ neighbor A y i := by
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hA i j))

lemma neighbor_nonneg {A : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {z : ι → ℝ} (h : ∀ j, 0 ≤ z j) (i : ι) : 0 ≤ neighbor A z i := by
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (h j))

lemma neighbor_add (A : ι → ι → ℝ) (z w : ι → ℝ) (i : ι) :
    neighbor A (z+w) i = neighbor A z i + neighbor A w i := by
  simp [neighbor, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma neighbor_sub (A : ι → ι → ℝ) (z w : ι → ℝ) (i : ι) :
    neighbor A (z-w) i = neighbor A z i - neighbor A w i := by
  simp [neighbor, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma continuous_neighbor (A : ι → ι → ℝ) (i : ι) :
    Continuous (fun z : ι → ℝ => neighbor A z i) := by
  unfold neighbor
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))

/-- All feasible nonnegative superharmonic height vectors below a ceiling. In
the chain case these are exactly the concave polygonal interpolants below the
ceiling with zero boundary heights. -/
def ChainPoly (A : ι → ι → ℝ) (U : ι → ℝ) : Set (ι → ℝ) :=
  {z | ∀ i, 0 ≤ z i ∧ z i ≤ U i ∧ neighbor A z i ≤ z i}

lemma chain_min_superharmonic {A : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {z w : ι → ℝ} (hz : ∀ i, neighbor A z i ≤ z i)
    (hw : ∀ i, neighbor A w i ≤ w i) (i : ι) :
    neighbor A (fun j => min (z j) (w j)) i ≤ min (z i) (w i) := by
  exact le_min ((neighbor_mono hA (fun j => min_le_left _ _) i).trans (hz i))
    ((neighbor_mono hA (fun j => min_le_right _ _) i).trans (hw i))

/-- If y lies below U+V, split it as z+w with nonnegative superharmonic parts
below U and V. This is the nontrivial inclusion in (2) of the S0004 proof. -/
theorem chain_split {A : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {U V y : ι → ℝ} (hU : ∀ i, 0 ≤ U i ∧ neighbor A U i ≤ U i)
    (hV : ∀ i, 0 ≤ V i ∧ neighbor A V i ≤ V i)
    (hy : y ∈ ChainPoly A (U+V)) :
    ∃ z ∈ ChainPoly A U, ∃ w ∈ ChainPoly A V, z+w = y := by
  classical
  let Z : Set (ι → ℝ) := {z | ∀ i,
    0 ≤ z i ∧ z i ≤ U i ∧ z i ≤ y i ∧ y i - V i ≤ z i ∧ neighbor A z i ≤ z i}
  have hclosed : IsClosed Z := by
    have H : Z = ⋂ i, {z : ι → ℝ | 0 ≤ z i} ∩ {z | z i ≤ U i} ∩
        {z | z i ≤ y i} ∩ {z | y i-V i ≤ z i} ∩ {z | neighbor A z i ≤ z i} := by
      ext z
      simp only [Z, mem_ofPred_eq, mem_iInter, mem_inter_iff]
      simp only [and_assoc]
    rw [H]
    apply isClosed_iInter
    intro i
    exact ((((isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)).inter
      (isClosed_le (continuous_apply i) continuous_const)).inter
      (isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_le (continuous_neighbor A i) (continuous_apply i))
  have hbounded : Z ⊆ Icc (0 : ι → ℝ) U := by
    intro z hz
    exact ⟨fun i => (hz i).1,fun i => (hz i).2.1⟩
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hclosed hbounded
  have hne : Z.Nonempty := by
    refine ⟨fun i => min (U i) (y i),?_⟩
    intro i
    refine ⟨le_min (hU i).1 (hy i).1,min_le_left _ _,min_le_right _ _,le_min ?_ ?_,?_⟩
    · have h := (hy i).2.1
      change y i ≤ U i + V i at h
      linarith only [h]
    · linarith only [(hV i).1]
    · exact chain_min_superharmonic hA (fun j => (hU j).2) (fun j => (hy j).2.2) i
  have hc : Continuous (fun z : ι → ℝ => ∑ i, z i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  obtain ⟨z,hz,hmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
  have hdrop : ∀ i, z i - neighbor A z i ≤ y i - neighbor A y i := by
    intro i
    by_cases h0 : z i = 0
    · have hAz := neighbor_nonneg hA (fun j => (hz j).1) i
      linarith only [h0,hAz,(hy i).2.2]
    by_cases hcontact : z i = y i - V i
    · have hm := neighbor_mono hA (fun j => (hz j).2.2.2.1 : ∀ j, (y-V) j ≤ z j) i
      change neighbor A (y-V) i ≤ neighbor A z i at hm
      rw [neighbor_sub] at hm
      linarith only [hcontact,hm,(hV i).2]
    have heq : z i = neighbor A z i := by
      by_contra hneq
      have hδ : 0 < z i - neighbor A z i := sub_pos.mpr (lt_of_le_of_ne (hz i).2.2.2.2 (Ne.symm hneq))
      have hpos : 0 < z i := lt_of_le_of_ne (hz i).1 (Ne.symm h0)
      have hobs : 0 < z i-(y i-V i) := sub_pos.mpr (lt_of_le_of_ne (hz i).2.2.2.1 (Ne.symm hcontact))
      let ε : ℝ := min (z i) (min (z i-(y i-V i)) (z i-neighbor A z i))/2
      have hε : 0 < ε := div_pos (lt_min hpos (lt_min hobs hδ)) (by norm_num)
      have hε1 : ε ≤ z i := by
        have hm := min_le_left (z i) (min (z i-(y i-V i)) (z i-neighbor A z i))
        dsimp [ε] at hm hε ⊢
        linarith only [hm,hε]
      have hε2 : ε ≤ z i-(y i-V i) := by
        have hm := (min_le_right (z i) (min (z i-(y i-V i)) (z i-neighbor A z i))).trans
          (min_le_left (z i-(y i-V i)) (z i-neighbor A z i))
        dsimp [ε] at hm hε ⊢
        linarith only [hm,hε]
      have hε3 : ε ≤ z i-neighbor A z i := by
        have hm := (min_le_right (z i) (min (z i-(y i-V i)) (z i-neighbor A z i))).trans
          (min_le_right (z i-(y i-V i)) (z i-neighbor A z i))
        dsimp [ε] at hm hε ⊢
        linarith only [hm,hε]
      let z' := Function.update z i (z i-ε)
      have hzle : ∀ j, z' j ≤ z j := by
        intro j
        by_cases hj : j = i
        · subst j; simpa [z'] using (sub_le_self (z i) hε.le)
        · simp [z',Function.update_of_ne hj]
      have hz' : z' ∈ Z := by
        intro j
        refine ⟨?_,(hzle j).trans (hz j).2.1,(hzle j).trans (hz j).2.2.1,?_,?_⟩
        · by_cases hj : j=i
          · subst j; simpa [z'] using (sub_nonneg.mpr hε1)
          · simpa [z',Function.update_of_ne hj] using (hz j).1
        · by_cases hj : j=i
          · subst j; simp only [z',Function.update_self]; linarith only [hε2]
          · simpa [z',Function.update_of_ne hj] using (hz j).2.2.2.1
        · apply (neighbor_mono hA hzle j).trans
          by_cases hj : j=i
          · subst j; simp only [z',Function.update_self]; linarith only [hε3]
          · simpa [z',Function.update_of_ne hj] using (hz j).2.2.2.2
      have hsum : (∑ j, z' j) = (∑ j, z j) - ε := by
        simp [z',Finset.sum_update_of_mem (Finset.mem_univ i)]
      have hmin' := hmin hz'
      change (∑ j, z j) ≤ (∑ j, z' j) at hmin'
      rw [hsum] at hmin'
      linarith only [hmin',hε]
    linarith only [heq,(hy i).2.2]
  refine ⟨z,fun i => ⟨(hz i).1,(hz i).2.1,(hz i).2.2.2.2⟩,y-z,?_ ,by simp⟩
  intro i
  refine ⟨?_,?_,?_⟩
  · change 0 ≤ y i-z i; linarith only [(hz i).2.2.1]
  · change y i-z i ≤ V i; linarith only [(hz i).2.2.2.1]
  · rw [neighbor_sub]
    change neighbor A y i-neighbor A z i ≤ y i-z i
    linarith only [hdrop i]

/-- Exact Minkowski sum identity for the full chain polytope, including weak
ceilings. No strict convexity, dimension restriction, or nondegeneracy needed. -/
theorem chainPoly_add {A : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {U V : ι → ℝ} (hU : ∀ i, 0 ≤ U i ∧ neighbor A U i ≤ U i)
    (hV : ∀ i, 0 ≤ V i ∧ neighbor A V i ≤ V i) :
    ChainPoly A (U+V) = ChainPoly A U + ChainPoly A V := by
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,w,hw,hzw⟩ := chain_split hA hU hV hy
    exact ⟨z,hz,w,hw,hzw⟩
  · rintro ⟨z,hz,w,hw,rfl⟩ i
    refine ⟨?_,?_,?_⟩
    · exact add_nonneg (hz i).1 (hw i).1
    · exact add_le_add (hz i).2.1 (hw i).2.1
    · rw [neighbor_add]
      exact add_le_add (hz i).2.2 (hw i).2.2

end KiwiLean.S0004
