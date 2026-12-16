import KiwiLean.R404.VolumeFunctionalGraph
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-! R404 VOLUME: sum a nonnegative symmetric kernel along an
outdegree-one graph with one vertex anchored. Each elimination has
at most two incident factors. Three elementary local sums, for
degree zero, one and two, suffice for every finite graph. -/

noncomputable section

open Set Finset Function
open scoped Classical BigOperators

namespace KiwiLean.R404.VolumeGraph

universe u v

variable {β : Type v} [Fintype β]

structure LocalSummation (W : β → β → ℝ) (C : ℝ) : Prop where
  kernel_nonneg : ∀ a b, 0 ≤ W a b
  kernel_symm : ∀ a b, W a b = W b a
  zero_edges : (Fintype.card β : ℝ) ≤ C
  one_edge : ∀ a, (∑ y, W a y) ≤ C
  two_edges : ∀ a b, (∑ y, W a y * W b y) ≤ C

theorem LocalSummation.bound_nonneg {W : β → β → ℝ} {C : ℝ} (h : LocalSummation W C) :
    0 ≤ C := (Nat.cast_nonneg _).trans h.zero_edges

theorem local_sum_of_card_le_two {W : β → β → ℝ} {C : ℝ} (h : LocalSummation W C)
    {δ : Type*} (D : Finset δ) (hD : D.card ≤ 2) (f : δ → β) :
    (∑ y : β, ∏ e ∈ D, W (f e) y) ≤ C := by
  rcases Nat.lt_or_ge D.card 1 with h₀ | h₁
  · have he : D = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [he] using h.zero_edges
  · by_cases h₁' : D.card = 1
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h₁'
      simpa using h.one_edge (f a)
    · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (show D.card = 2 by omega)
      simpa [hab] using h.two_edges (f a) (f b)

variable {ι : Type u} [Fintype ι]

def graphWeight (W : β → β → ℝ) (E : Finset (ι × ι)) (x : ι → β) : ℝ :=
  ∏ e ∈ E, W (x e.1) (x e.2)

omit [Fintype ι] in
theorem graphWeight_nonneg {W : β → β → ℝ} {C : ℝ} (h : LocalSummation W C)
    (E : Finset (ι × ι)) (x : ι → β) : 0 ≤ graphWeight W E x :=
  Finset.prod_nonneg fun _ _ => h.kernel_nonneg _ _

theorem sum_extend_one_vertex_le {W : β → β → ℝ} {C : ℝ} (h : LocalSummation W C)
    (E : Finset (ι × ι)) (hLoop : Loopless E) (root j : ι) (hj : root ≠ j) (b : β)
    (hdeg : (incident E j).card ≤ 2)
    (x : AnchoredAssignment (⟨root,hj⟩ : Without j) b) :
    (∑ y : β, graphWeight W E ((deleteAssignmentEquiv root j b hj).symm (y,x)).val) ≤
      C * graphWeight W (removeVertex E j) x.val := by
  let e := deleteAssignmentEquiv root j b hj
  let xFull (y : β) := (e.symm (y,x)).val
  let base (i : ι) := if hi : i = j then b else x.val ⟨i,hi⟩
  let other (d : ι × ι) := if d.1 = j then base d.2 else base d.1
  have hOther (y : β) (i : ι) (hi : i ≠ j) : xFull y i = base i := by
    rw [show base i = x.val ⟨i,hi⟩ from dite_eq_right hi]
    exact deleteAssignmentEquiv_symm_other root j b hj y x ⟨i,hi⟩
  have hHere (y : β) : xFull y j = y := deleteAssignmentEquiv_symm_same root j b hj y x
  have hI (y : β) : graphWeight W (incident E j) (xFull y) =
      ∏ d ∈ incident E j, W (other d) y := by
    unfold graphWeight
    apply Finset.prod_congr rfl
    intro d hd
    obtain ⟨he,hj'⟩ := Finset.mem_filter.mp hd
    rcases hj' with hj₁ | hj₂
    · have hne : d.2 ≠ j := fun h' => hLoop _ he (hj₁.trans h'.symm)
      rw [hj₁,hHere,hOther y _ hne,h.kernel_symm]
      simp only [other,hj₁,ite_true]
    · have hne : d.1 ≠ j := fun h' => hLoop _ he (h'.trans hj₂.symm)
      rw [hj₂,hHere,hOther y _ hne]
      simp only [other,hne,ite_false]
  have hS (y : β) : graphWeight W (surviving E j) (xFull y) =
      graphWeight W (removeVertex E j) x.val := by
    unfold graphWeight
    rw [← removeVertex_image,Finset.prod_image (fun _ _ _ _ h' => edgeProjection_injective j h')]
    apply Finset.prod_congr rfl
    intro d _
    change W (xFull y d.1.val) (xFull y d.2.val) = W (x.val d.1) (x.val d.2)
    rw [show xFull y d.1.val = x.val d.1 from deleteAssignmentEquiv_symm_other root j b hj y x d.1,
      show xFull y d.2.val = x.val d.2 from deleteAssignmentEquiv_symm_other root j b hj y x d.2]
  have hSplit (y : β) : graphWeight W E (xFull y) =
      (∏ d ∈ incident E j, W (other d) y) * graphWeight W (removeVertex E j) x.val := by
    rw [← hI,← hS]
    conv_lhs => unfold graphWeight; rw [← incident_union_surviving E j]
    exact Finset.prod_union (incident_disjoint_surviving E j)
  change (∑ y : β, graphWeight W E (xFull y)) ≤ _
  simp_rw [hSplit]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (local_sum_of_card_le_two h _ hdeg other)
    (graphWeight_nonneg h _ _)

omit [Fintype ι] in
theorem anchoredGraph_sum_le_aux {W : β → β → ℝ} {C : ℝ} (h : LocalSummation W C) (n : ℕ) :
    ∀ {I : Type u} [Fintype I] (root : I) (b : β) (E : Finset (I × I)),
      Fintype.card I = n → Loopless E → OutDegreeOne E →
      (∑ x : AnchoredAssignment root b, graphWeight W E x.val) ≤ C^(Fintype.card I-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ root b E hCard hLoop hOut
    by_cases hSmall : Fintype.card I ≤ 1
    · have hAll (i : I) : i = root :=
        Finset.card_le_one_iff.mp (by simpa using hSmall) (Finset.mem_univ i) (Finset.mem_univ root)
      have hEmpty : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun d hd => hLoop d hd ((hAll d.1).trans (hAll d.2).symm)
      have hOne : Fintype.card (AnchoredAssignment root b) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => b,rfl⟩,fun x => Subtype.ext (funext
          fun i => (congrArg x.val (hAll i)).trans x.property)⟩
      simp only [hEmpty,graphWeight,Finset.prod_empty,Finset.sum_const,Finset.card_univ,hOne,
        one_nsmul,show Fintype.card I-1 = 0 by omega,pow_zero,le_rfl]
    · obtain ⟨j,hj,hIncoming⟩ := exists_nonAnchor_incoming_le_one E hOut hLoop root (by omega)
      let root' : Without j := ⟨root,hj.symm⟩
      let e := deleteAssignmentEquiv root j b hj.symm
      let E' := removeVertex E j
      have hDeg := card_incident_le_two E hOut hIncoming
      have hCard' := card_without j
      have hN : Fintype.card (Without j) < n := by omega
      have hRec := ih _ hN root' b E' rfl (removeVertex_loopless E j hLoop)
        (removeVertex_outDegreeOne E j hOut)
      calc
        _ = ∑ z : β × AnchoredAssignment root' b, graphWeight W E (e.symm z).val :=
          (e.symm.sum_comp fun x => graphWeight W E x.val).symm
        _ = ∑ x : AnchoredAssignment root' b, ∑ y : β, graphWeight W E (e.symm (y,x)).val :=
          Fintype.sum_prod_type_right _
        _ ≤ ∑ x : AnchoredAssignment root' b, C * graphWeight W E' x.val :=
          Finset.sum_le_sum fun x _ => sum_extend_one_vertex_le h E hLoop root j hj.symm b hDeg x
        _ ≤ C * C^(Fintype.card (Without j)-1) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hRec h.bound_nonneg
        _ = _ := by
          rw [mul_comm C,← pow_succ]
          congr 1
          omega

theorem anchoredGraph_sum_le {W : β → β → ℝ} {C : ℝ} (h : LocalSummation W C)
    (root : ι) (b : β) (E : Finset (ι × ι)) (hLoop : Loopless E) (hOut : OutDegreeOne E) :
    (∑ x : AnchoredAssignment root b, graphWeight W E x.val) ≤ C^(Fintype.card ι-1) :=
  anchoredGraph_sum_le_aux h _ root b E rfl hLoop hOut

#print axioms sum_extend_one_vertex_le
#print axioms anchoredGraph_sum_le

end KiwiLean.R404.VolumeGraph
