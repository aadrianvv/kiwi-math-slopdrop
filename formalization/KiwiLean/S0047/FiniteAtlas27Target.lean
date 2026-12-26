import KiwiLean.S0047.FiniteAtlas27EdgeTest
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteTwentySevenEdges

/-! The two-column exception at degree 27 needs just fifty classes
once the source character and its two complete energies are known. -/
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl YoungDiagram FiniteCore FiniteCore.TwentySeven Shape
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem pair_test : shortPairCheck 27 directEndpoint X U order (fun _ => 50) edge = true := by
  unfold order
  rw [check_eq verified,←scan_endpoint_eq]
  exact test_edge

private theorem single_check {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α)
    (t : Tableau n μ) (p : Bool)
    (X : Multiset ℕ → ℤ) (U : Bool → ℤ) (order : List (Multiset ℕ))
    (lim : List ℕ → ℕ)
    (ener : ∀ q : Bool, energy (quickClassCatalogue n) (classSize n) (twiceSignedRow q X) = U q)
    (hX : ∀ c ∈ quickClassCatalogue n, X c =
      directEndpoint α.rowLens (quickFullRows n c))
    (valid : ∀ u ∈ order, u ∈ quickClassCatalogue n)
    (hr : shortPairCheck n directEndpoint X U order lim μ.rowLens = true)
    (hb : rowNeedsBoth μ.rowLens = true) : 0 < signedMultiplicity a t p := by
  simp only [shortPairCheck,hb,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hr
  let Y := shortTarget n directEndpoint μ.rowLens
  let cut := prefixAt order (lim μ.rowLens)
  have hc : prefixGood n X Y U cut p = true := by
    cases p
    · exact hr.2
    · exact hr.1
  have H := of_decide_eq_true hc
  apply signedMultiplicity_pos_of_class_certificate a t p X Y _ _ cut _ H.1
  · simpa only [←quickClassCatalogue_eq,ener] using H.2
  · intro g
    rw [hX _ (by rw [quickClassCatalogue_eq]; exact cycleType_mem g),quickFullRows_eq,fullCycleRows_perm]
    exact (directEndpoint_correct n).genuine le_rfl a g
  · intro g
    exact shortTarget_genuine t le_rfl directEndpoint (directEndpoint_correct n) g
  · intro u hu
    rw [←quickClassCatalogue_eq]
    exact valid u (List.mem_of_mem_take (List.mem_toFinset.mp hu))

attribute [local irreducible] X U order entries finiteSource finiteSourceRows signedMultiplicity in
theorem edge_of_energy
    (norm : ((quickPartitionRows 27 27).map (sourceTerm 27 X)).sum = (Nat.factorial 27:ℤ))
    (src : (quickPartitionRows 27 27).all sourceCheck = true)
    (ener : ∀ p : Bool, energy (quickClassCatalogue 27) (classSize 27) (twiceSignedRow p X) = U p) :
    Edge := by
  intro μ t eq p
  let a := canonicalTableau _ (finiteSource_card 17)
  have hX : ∀ c ∈ quickClassCatalogue 27, X c =
      directEndpoint (finiteSource 17).rowLens (quickFullRows 27 c) := by
    apply sparse_source (n:=27) a X norm
    rw [source_rows,←scan_source_eq]
    exact src
  have hr := pair_test
  rw [←eq] at hr
  have hb : rowNeedsBoth μ.rowLens = true := by rw [eq];decide
  exact Occurs.from_one a t (single_check a t p X U order (fun _ => 50) ener hX order_valid hr hb)

#print axioms edge_of_energy
end
end KiwiLean.S0047.FiniteAtlas27
