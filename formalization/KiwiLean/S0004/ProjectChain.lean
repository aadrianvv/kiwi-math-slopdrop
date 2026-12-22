import KiwiLean.S0004.MinkowskiChains
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Projecting a chain polytope along one removable node is exact. In a path
this is linear interpolation of the deleted height. We prove it for every
finite nonnegative neighbour matrix, via its explicit Schur complement. -/
namespace KiwiLean.S0004

open Set
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

/-- The harmonic height at a deleted node, given the other heights. -/
noncomputable def deletedHeight (A : Option ι → Option ι → ℝ) (z : ι → ℝ) : ℝ :=
  (∑ j, A none (some j) * z j) / (1 - A none none)

/-- New matrix after removing `none` from the obstacle problem. -/
noncomputable def eliminateNode (A : Option ι → Option ι → ℝ) (i j : ι) : ℝ :=
  A (some i) (some j) + (A (some i) none / (1 - A none none)) * A none (some j)

/-- A candidate full vector with the smallest permissible deleted height. -/
noncomputable def harmonicInsert (A : Option ι → Option ι → ℝ) (z : ι → ℝ) : Option ι → ℝ
  | none => deletedHeight A z
  | some i => z i

lemma deletedHeight_le (A : Option ι → Option ι → ℝ) (hdiag : A none none < 1)
    {y : Option ι → ℝ} (hy : neighbor A y none ≤ y none) :
    deletedHeight A (fun j => y (some j)) ≤ y none := by
  apply (div_le_iff₀ (sub_pos.mpr hdiag)).mpr
  rw [neighbor,Fintype.sum_option] at hy
  linarith

lemma deletedHeight_mono (A : Option ι → Option ι → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : A none none < 1) {z w : ι → ℝ} (h : ∀ j, z j ≤ w j) :
    deletedHeight A z ≤ deletedHeight A w := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hdiag.le)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hA _ _)

lemma deletedHeight_nonneg (A : Option ι → Option ι → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : A none none < 1) {z : ι → ℝ} (hz : ∀ j, 0 ≤ z j) : 0 ≤ deletedHeight A z :=
  div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hA _ _) (hz j)) (sub_nonneg.mpr hdiag.le)

lemma neighbor_harmonicInsert_none (A : Option ι → Option ι → ℝ) (hdiag : A none none < 1)
    (z : ι → ℝ) : neighbor A (harmonicInsert A z) none = harmonicInsert A z none := by
  simp only [neighbor,Fintype.sum_option,harmonicInsert,deletedHeight]
  field_simp [ne_of_gt (sub_pos.mpr hdiag)]
  ring

lemma neighbor_harmonicInsert_some (A : Option ι → Option ι → ℝ) (z : ι → ℝ) (i : ι) :
    neighbor A (harmonicInsert A z) (some i) = neighbor (eliminateNode A) z i := by
  simp only [neighbor,Fintype.sum_option,harmonicInsert,deletedHeight,eliminateNode,
    add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  ring

omit [Fintype ι] in
lemma eliminateNode_nonneg (A : Option ι → Option ι → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : A none none < 1) (i j : ι) : 0 ≤ eliminateNode A i j :=
  add_nonneg (hA _ _) (mul_nonneg (div_nonneg (hA _ _) (sub_nonneg.mpr hdiag.le)) (hA _ _))

/-- Exact projection, not merely inclusion. Only the upper obstacle's inequality
at the removed node is needed for completion of every feasible restricted vector. -/
theorem project_chainPoly (A : Option ι → Option ι → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : A none none < 1) (U : Option ι → ℝ) (hU : neighbor A U none ≤ U none) :
    (fun y : Option ι → ℝ => fun i => y (some i)) '' ChainPoly A U =
      ChainPoly (eliminateNode A) (fun i => U (some i)) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    refine ⟨(hy (some i)).1,(hy (some i)).2.1,?_⟩
    rw [← neighbor_harmonicInsert_some]
    apply (neighbor_mono hA _ (some i)).trans (hy (some i)).2.2
    intro j
    cases j with
    | none => exact deletedHeight_le A hdiag (hy none).2.2
    | some j => rfl
  · intro hz
    refine ⟨harmonicInsert A z,?_,rfl⟩
    intro j
    cases j with
    | none =>
      refine ⟨deletedHeight_nonneg A hA hdiag (fun i => (hz i).1),?_,
        (neighbor_harmonicInsert_none A hdiag z).le⟩
      exact (deletedHeight_mono A hA hdiag fun i => (hz i).2.1).trans (deletedHeight_le A hdiag hU)
    | some i => exact ⟨(hz i).1,(hz i).2.1,(neighbor_harmonicInsert_some A z i).le.trans (hz i).2.2⟩

end KiwiLean.S0004
