import KiwiLean.R033.PhysicalDriftOneSign
/-! Retain the actual negative-argument (second) Gaussian channel, while
removing the positive-argument wall. This does not swap the raw law or
invoke symmetry of the original iid coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def physicalSecondSign (F:FBM (1/2))(H:ℕ)(S:Set ℝ)(k:ℝ→ℝ):Set (DyadicWorld F):=
  {z|∀t∈S,(∑j:Fin (prefixCover H),ordinaryRefPulse F j.val ((H:ℝ)+2) (z j.val).1.2 t)≤k t}

theorem physical_second_union (F:FBM.{0} (1/2))(H:ℕ)(S:Set ℝ)(sc:IsCompact S)(k:ℝ→ℝ):
    physicalSecondSign F H S k=⋃j:ℕ,physicalSignedEvent F H S (fun _=>j) k:=by
  ext z;constructor
  · intro hz
    let f:=fun t:ℝ=>∑j:Fin (prefixCover H),ordinaryRefPulse F j.val ((H:ℝ)+2) (z j.val).1.1 t
    have cf:Continuous f:=by
      apply continuous_finsetSum;intro j _
      change Continuous (fun t=>ordinaryRefPulse F j.val ((H:ℝ)+2) (z j.val).1.1 t)
      let P:=clippedDyadWindow F (by norm_num:0<(2:ℝ)) (by positivity:0<(H:ℝ)+2) j.val
      have E:(fun t=>P.X t (z j.val).1.1)=(fun t=>ordinaryRefPulse F j.val ((H:ℝ)+2) (z j.val).1.1 t):=funext (clipped_refPulse F j.isLt (z j.val).1.1)
      rw [←E]
      exact P.cont _
    obtain ⟨B,hB⟩:=sc.bddAbove_image cf.continuousOn
    obtain ⟨n,hn⟩:=exists_nat_ge B
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    constructor
    · intro t ht;exact (hB (mem_image_of_mem f ht)).trans hn
    · exact hz
  · intro hz
    obtain ⟨n,hn⟩:=mem_iUnion.mp hz
    exact hn.2

theorem physical_second_sign_meas (F:FBM.{0} (1/2))(H:ℕ)(S:Set ℝ)(sc:IsCompact S)(ne:S.Nonempty)
    {k:ℝ→ℝ}(ck:Continuous k):MeasurableSet (physicalSecondSign F H S k):=by
  rw [physical_second_union F H S sc k]
  exact MeasurableSet.iUnion fun n=>physical_signed_meas F H S ne continuous_const ck

theorem physical_second_square (F:FBM.{0} (1/2))(W:Measure (DyadicWorld F))[IsFiniteMeasure W]
    (H:ℕ)(S:Set ℝ)(sc:IsCompact S)(ne:S.Nonempty){k:ℝ→ℝ}(ck:Continuous k)
    (f:DyadicWorld F→ℝ)(I:Integrable f W){C:ℝ}(cp:0≤C)
    (P:∀n:ℕ,((∫y in physicalSignedEvent F H S (fun _=>n) k,f y ∂W)/W.real (physicalSignedEvent F H S (fun _=>n) k))^2≤C):
    ((∫y in physicalSecondSign F H S k,f y ∂W)/W.real (physicalSecondSign F H S k))^2≤C:=by
  rw [physical_second_union F H S sc k]
  apply monotone_conditional_square W _ (fun n=>physical_signed_meas F H S ne continuous_const ck) _ f I cp P
  intro i j ij z hz
  exact ⟨fun t ht=>(hz.1 t ht).trans (by change (i:ℝ)≤j;exact_mod_cast ij),hz.2⟩

#print axioms physical_second_square
end KiwiLean.R033
