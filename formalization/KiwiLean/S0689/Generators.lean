module

public import KiwiLean.S0689.Quotient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open Filter Function Set Topology
open scoped Topology

def integerClassHom (p : ℕ → ℤ) (A : PositiveWeights) :
    ℤ →+ (Seq A ⧸ relations p A) where
  toFun := integerClass p A
  map_zero' := by simp [integerClass]
  map_add' := integerClass_add

@[simp] theorem integerClassHom_apply (p : ℕ → ℤ) (A : PositiveWeights) (x : ℤ) :
    integerClassHom p A x = integerClass p A x := rfl

@[simp] theorem integerClass_zero (p : ℕ → ℤ) (A : PositiveWeights) :
    integerClass p A 0 = 0 := by
  exact (integerClassHom p A).map_zero

theorem integerClass_zsmul (p : ℕ → ℤ) (A : PositiveWeights) (x y : ℤ) :
    integerClass p A (x * y) = x • integerClass p A y := by
  simpa only [integerClassHom_apply, Int.zsmul_eq_mul] using
    (integerClassHom p A).map_zsmul x y

theorem norm_integerClass_generator_le {p : ℕ → ℤ} {A : PositiveWeights}
    (hp0 : p 0 = 1) (i : ℕ) :
    ‖integerClass p A (p i)‖ ≤ A.coeff i := by
  rw [norm_integerClass hp0]
  calc
    General.norm p A.coeff (p i) ≤
        General.representationCost A.coeff (Finsupp.single i 1) :=
      General.norm_le_of_weightedSum (fun j ↦ (A.pos j).le) (by simp [General.weightedSum])
    _ = A.coeff i := by simp [General.representationCost]

theorem tendsto_integerClass_generator {p : ℕ → ℤ} {A : PositiveWeights}
    (hp0 : p 0 = 1) (ha : Tendsto A.coeff atTop (𝓝 0)) :
    Tendsto (fun i ↦ integerClass p A (p i)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  refine (norm_integerClass_generator_le hp0 n).trans_lt ?_
  have h := hN n hn
  simpa [Real.dist_eq, abs_of_pos (A.pos n)] using h

theorem integerClass_weightedSum_mem {p : ℕ → ℤ} {A : PositiveWeights}
    (U : AddSubgroup (Seq A ⧸ relations p A)) (c : ℕ →₀ ℤ)
    (hU : ∀ i ∈ c.support, integerClass p A (p i) ∈ U) :
    integerClass p A (General.weightedSum p c) ∈ U := by
  classical
  revert hU
  induction c using Finsupp.induction with
  | zero =>
      intro hU
      simp [General.weightedSum]
  | single_add i a c hi ha ih =>
      intro hU
      rw [General.weightedSum_add, integerClass_add]
      apply U.add_mem
      · have hi' : i ∈ (Finsupp.single i a + c).support := by
          simp [Finsupp.mem_support_iff, Finsupp.notMem_support_iff.mp hi, ha]
        have hsingle : General.weightedSum p (Finsupp.single i a) = a * p i := by
          simp [General.weightedSum]
        rw [hsingle, integerClass_zsmul]
        exact U.zsmul_mem (hU i hi') a
      · apply ih
        intro j hj
        apply hU j
        have hji : j ≠ i := by
          intro h
          subst j
          exact hi hj
        apply Finsupp.mem_support_iff.mpr
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with h
        · exact (hji h.symm).elim
        · simpa using Finsupp.mem_support_iff.mp hj

theorem eq_top_of_isOpen_of_eventually_generator_mem
    {p : ℕ → ℤ} {A : PositiveWeights} (hp0 : p 0 = 1)
    (U : AddSubgroup (Seq A ⧸ relations p A)) (hU : IsOpen (U : Set (Seq A ⧸ relations p A)))
    (hevent : ∀ᶠ i in atTop, integerClass p A (p i) ∈ U)
    (htail : ∀ n : ℕ, ∃ c : ℕ →₀ ℤ, General.weightedSum p c = 1 ∧
      ∀ i ∈ c.support, n ≤ i) : U = ⊤ := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp hevent
  obtain ⟨c, hc, hcs⟩ := htail n
  have h1 : integerClass p A 1 ∈ U := by
    rw [← hc]
    exact integerClass_weightedSum_mem U c (fun i hi ↦ hn i (hcs i hi))
  have hall : ∀ x : ℤ, integerClass p A x ∈ U := by
    intro x
    rw [show x = x * 1 by simp, integerClass_zsmul]
    exact U.zsmul_mem h1 x
  have hUclosed : IsClosed (U : Set (Seq A ⧸ relations p A)) := U.isClosed_of_isOpen hU
  apply eq_top_iff.mpr
  intro q _
  have hsubset : Set.range (integerClass p A) ⊆ (U : Set (Seq A ⧸ relations p A)) := by
    rintro _ ⟨x, rfl⟩
    exact hall x
  have hclose := closure_minimal hsubset hUclosed
  apply hclose
  rw [(denseRange_integerClass hp0).closure_eq]
  exact Set.mem_univ q

theorem eq_top_of_isOpen_of_tendsto_generator
    {p : ℕ → ℤ} {A : PositiveWeights} (hp0 : p 0 = 1)
    (hgen : Tendsto (fun i ↦ integerClass p A (p i)) atTop (𝓝 0))
    (htail : ∀ n : ℕ, ∃ c : ℕ →₀ ℤ, General.weightedSum p c = 1 ∧
      ∀ i ∈ c.support, n ≤ i)
    (U : AddSubgroup (Seq A ⧸ relations p A))
    (hU : IsOpen (U : Set (Seq A ⧸ relations p A))) : U = ⊤ := by
  apply eq_top_of_isOpen_of_eventually_generator_mem hp0 U hU _ htail
  exact hgen.eventually (hU.mem_nhds (zero_mem U))

theorem topologicalClosure_zmultiples_integerClass_eq_top
    {p : ℕ → ℤ} {A : PositiveWeights} (hp0 : p 0 = 1)
    (hopen : ∀ U : AddSubgroup (Seq A ⧸ relations p A),
      IsOpen (U : Set (Seq A ⧸ relations p A)) → U = ⊤)
    (r : ℤ) (hr : r ≠ 0) :
    (AddSubgroup.zmultiples (integerClass p A r)).topologicalClosure = ⊤ := by
  let H : AddSubgroup (Seq A ⧸ relations p A) :=
    (AddSubgroup.zmultiples (integerClass p A r)).topologicalClosure
  let g : ℤ →+ ((Seq A ⧸ relations p A) ⧸ H) :=
    (QuotientAddGroup.mk' H).comp (integerClassHom p A)
  have hg_apply (x : ℤ) : g x = (integerClass p A x : (Seq A ⧸ relations p A) ⧸ H) := rfl
  have hr0 : integerClass p A r ∈ AddSubgroup.zmultiples (integerClass p A r) := by
    simp
  have hrH : integerClass p A r ∈ H := AddSubgroup.le_topologicalClosure _ hr0
  have hnegr : integerClass p A (-r) = -integerClass p A r := by
    simpa only [integerClassHom_apply] using (integerClassHom p A).map_neg r
  have hnegH : integerClass p A (-r) ∈ H := by
    rw [hnegr]
    exact H.neg_mem hrH
  have hg_nat : g (r.natAbs : ℤ) = 0 := by
    obtain h | h := Int.natAbs_eq r
    · rw [← h, hg_apply]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hrH
    · have hn : (r.natAbs : ℤ) = -r := by omega
      rw [hn, hg_apply]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hnegH
  have hg_dense : DenseRange g := by
    have hcomp := (QuotientAddGroup.mk'_surjective H).denseRange.comp
      (denseRange_integerClass hp0) (QuotientAddGroup.continuous_mk)
    simpa [g, Function.comp_def] using hcomp
  let n : ℕ := r.natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hr
  let _ : NeZero n := ⟨hn⟩
  let lift : ZMod n →+ ((Seq A ⧸ relations p A) ⧸ H) := ZMod.lift n ⟨g, hg_nat⟩
  have hfinite : (Set.range g).Finite := by
    apply (Set.finite_range lift).subset
    rintro _ ⟨x, rfl⟩
    refine ⟨(x : ZMod n), ?_⟩
    simp [lift]
  let _ : IsClosed (H : Set (Seq A ⧸ relations p A)) :=
    AddSubgroup.isClosed_topologicalClosure _
  let _ : T1Space ((Seq A ⧸ relations p A) ⧸ H) := by infer_instance
  have hrange : Set.range g = Set.univ := by
    calc
      Set.range g = closure (Set.range g) := hfinite.isClosed.closure_eq.symm
      _ = Set.univ := hg_dense.closure_eq
  let _ : Finite ((Seq A ⧸ relations p A) ⧸ H) :=
    Set.finite_univ_iff.mp (hrange ▸ hfinite)
  let _ : H.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  apply hopen H
  exact AddSubgroup.isOpen_of_isClosed_of_finiteIndex H
    (AddSubgroup.isClosed_topologicalClosure _)

theorem topologicalClosure_zmultiples_integerClass_eq_top_of_tendsto
    {p : ℕ → ℤ} {A : PositiveWeights} (hp0 : p 0 = 1)
    (hgen : Tendsto (fun i ↦ integerClass p A (p i)) atTop (𝓝 0))
    (htail : ∀ n : ℕ, ∃ c : ℕ →₀ ℤ, General.weightedSum p c = 1 ∧
      ∀ i ∈ c.support, n ≤ i)
    (r : ℤ) (hr : r ≠ 0) :
    (AddSubgroup.zmultiples (integerClass p A r)).topologicalClosure = ⊤ := by
  apply topologicalClosure_zmultiples_integerClass_eq_top hp0 _ r hr
  intro U hU
  exact eq_top_of_isOpen_of_tendsto_generator hp0 hgen htail U hU

theorem dense_cyclic_integerClasses_of_admissible
    {p : ℕ → ℤ} {A : PositiveWeights} (hp0 : p 0 = 1)
    (ha : Tendsto A.coeff atTop (𝓝 0))
    (htail : ∀ n : ℕ, ∃ c : ℕ →₀ ℤ, General.weightedSum p c = 1 ∧
      ∀ i ∈ c.support, n ≤ i) :
    Tendsto (fun i ↦ integerClass p A (p i)) atTop (𝓝 0) ∧
      ∀ r : ℤ, r ≠ 0 →
        (AddSubgroup.zmultiples (integerClass p A r)).topologicalClosure = ⊤ := by
  have hgen := tendsto_integerClass_generator hp0 ha
  exact ⟨hgen, fun r hr ↦
    topologicalClosure_zmultiples_integerClass_eq_top_of_tendsto hp0 hgen htail r hr⟩

end

end KiwiLean.S0689.Weighted
