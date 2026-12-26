import KiwiLean.S0047.FiniteStripReconstruction
import KiwiLean.S0047.FiniteTwoRowBoundaryActual
import KiwiLean.S0047.FiniteShortPrefix

/-! Only the targets outside the two-row boundary and the removable
first-row strip need a spectral prefix. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

def narrowCheck (g : ℕ) (check : List ℕ → Bool) (v : List ℕ) : Bool :=
  if v.length ≤ 2 ∨ max 2 (readRow v 1)+g ≤ readRow v 0 then true else check v

def Narrow (i : Fin 55) (g : ℕ) : Prop :=
  ∀ (a : Tableau (i.val+10) (finiteSource i)) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ), ExteriorRequired μ → 3 ≤ μ.colLen 0 →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+g →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem strip_step (s : Fin 49)
    (donor : OptimalSplitSource (canonicalTableau (finiteSource (stripDonor s))
      (finiteSource_card (stripDonor s))))
    (narrow : Narrow (stripIndex s) (stripGap s))
    (a : Tableau ((stripIndex s).val+10) (finiteSource (stripIndex s))) :
    OptimalSplitSource a := by
  apply (optimal_iff_double_required (by omega) a (finiteSource_self_conjugate _)).mpr
  intro μ t req
  by_cases low : μ.colLen 0 ≤ 2
  · obtain ⟨yes,no⟩ := finite_two_row_actual (stripIndex s) (by unfold stripIndex;simp) a t low
    refine ⟨yes,no.mpr ?_⟩
    have pos : 0 < μ.colLen 0 := by
      by_contra! h
      have z := rowPrefix_eq_card μ (k:=0) (by omega)
      have size : μ.card = (stripIndex s).val+10 := by simpa using (Fintype.card_congr t).symm
      simp [rowPrefix,size] at z
    unfold ExteriorRequired at req
    omega
  by_cases wide : max 2 (μ.rowLen 1)+stripGap s ≤ μ.rowLen 0
  · have H := finite_strip_of_donor s μ t (by omega) (by omega) (by omega) donor
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  exact narrow a t req (by omega) (by omega)

theorem narrow_of_prefix {i : Fin 55} {N g : ℕ}
    (hN : i.val+10 ≤ N) (F : RowEvaluator) (hF : RowEvaluatorCorrect N F)
    (X : Multiset ℕ → ℤ) (U : Bool → ℤ) (order : List (Multiset ℕ)) (limit : List ℕ → ℕ)
    (hX : ∀ u ∈ quickClassCatalogue (i.val+10), X u =
      F (finiteSource i).rowLens (quickFullRows (i.val+10) u))
    (hU : ∀ p, energy (quickClassCatalogue (i.val+10)) (classSize (i.val+10)) (twiceSignedRow p X) = U p)
    (ho : ∀ u ∈ order, u ∈ quickClassCatalogue (i.val+10))
    (hk : (quickPartitionRows (i.val+10) (i.val+10)).all
      (narrowCheck g (shortPairCheck (i.val+10) F X U order limit)) = true) :
    Narrow i g := by
  intro a μ t hreq height thin
  let n := i.val+10
  have hμ : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have hr := List.all_eq_true.mp hk μ.rowLens (by rw [quickPartitionRows_eq,←hμ];exact rowLens_in_partitionRows μ)
  rw [narrowCheck,length_rowLens,readRow_rowLens,readRow_rowLens,ite_eq_right (by omega)] at hr
  have hb : rowNeedsBoth μ.rowLens = true := by simpa only [rowNeedsBoth,length_rowLens,
    readRow_rowLens,decide_eq_true_eq,ExteriorRequired] using hreq
  simp only [shortPairCheck,hb,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hr
  let Y := shortTarget n F μ.rowLens
  let cut := prefixAt order (limit μ.rowLens)
  have hh (p : Bool) (hc : prefixGood n X Y U cut p = true) : 0 < signedMultiplicity a t p := by
    have H := of_decide_eq_true hc
    apply signedMultiplicity_pos_of_class_certificate a t p X Y _ _ cut _ H.1
    · simpa only [←quickClassCatalogue_eq,hU] using H.2
    · intro g
      rw [hX _ (by rw [quickClassCatalogue_eq]; exact cycleType_mem g),quickFullRows_eq,fullCycleRows_perm]
      exact hF.genuine hN a g
    · intro g
      exact shortTarget_genuine t hN F hF g
    · intro u hu
      rw [←quickClassCatalogue_eq]
      exact ho u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
  exact ⟨hh true hr.1,hh false hr.2⟩

#print axioms strip_step
#print axioms narrow_of_prefix
end
end KiwiLean.S0047.FiniteCore
