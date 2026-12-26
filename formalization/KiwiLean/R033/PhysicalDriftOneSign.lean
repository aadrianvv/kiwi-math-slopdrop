import KiwiLean.R033.PhysicalEventRegular
import KiwiLean.R033.PhysicalDriftMonotone
/-! Erase the unused positive-channel reference wall by letting its constant
height tend to infinity. The conditioning event left behind is exactly the
single genuine Gaussian survival in the opposite-sign channel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def physicalFirstSign (F:FBM (1/2))(H:ℕ)(S:Set ℝ)(k:ℝ→ℝ):Set (DyadicWorld F):=
  {z|∀t∈S,(∑j:Fin (prefixCover H),ordinaryRefPulse F j.val ((H:ℝ)+2) (z j.val).1.1 t)≤k t}

theorem physical_first_union (F:FBM.{0} (1/2))(H:ℕ)(S:Set ℝ)(sc:IsCompact S)(k:ℝ→ℝ):
    physicalFirstSign F H S k=⋃j:ℕ,physicalSignedEvent F H S k (fun _=>j):=by
  ext z;constructor
  · intro hz
    let f:=fun t:ℝ=>∑j:Fin (prefixCover H),ordinaryRefPulse F j.val ((H:ℝ)+2) (z j.val).1.2 t
    have cf:Continuous f:=by
      apply continuous_finsetSum;intro j _
      change Continuous (fun t=>ordinaryRefPulse F j.val ((H:ℝ)+2) (z j.val).1.2 t)
      let P:=clippedDyadWindow F (by norm_num:0<(2:ℝ)) (by positivity:0<(H:ℝ)+2) j.val
      have E:(fun t=>P.X t (z j.val).1.2)=(fun t=>ordinaryRefPulse F j.val ((H:ℝ)+2) (z j.val).1.2 t):=funext (clipped_refPulse F j.isLt (z j.val).1.2)
      rw [←E]
      exact P.cont _
    obtain ⟨B,hB⟩:=sc.bddAbove_image cf.continuousOn
    obtain ⟨n,hn⟩:=exists_nat_ge B
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    constructor
    · exact hz
    · intro t ht;exact (hB (mem_image_of_mem f ht)).trans hn
  · intro hz
    obtain ⟨n,hn⟩:=mem_iUnion.mp hz
    exact hn.1

theorem physical_first_sign_meas (F:FBM.{0} (1/2))(H:ℕ)(S:Set ℝ)(sc:IsCompact S)(ne:S.Nonempty)
    {k:ℝ→ℝ}(ck:Continuous k):MeasurableSet (physicalFirstSign F H S k):=by
  rw [physical_first_union F H S sc k]
  exact MeasurableSet.iUnion fun n=>physical_signed_meas F H S ne ck continuous_const

theorem physical_first_square (F:FBM.{0} (1/2))(W:Measure (DyadicWorld F))[IsFiniteMeasure W]
    (H:ℕ)(S:Set ℝ)(sc:IsCompact S)(ne:S.Nonempty){k:ℝ→ℝ}(ck:Continuous k)
    (f:DyadicWorld F→ℝ)(I:Integrable f W){C:ℝ}(cp:0≤C)
    (P:∀n:ℕ,((∫y in physicalSignedEvent F H S k (fun _=>n),f y ∂W)/W.real (physicalSignedEvent F H S k (fun _=>n)))^2≤C):
    ((∫y in physicalFirstSign F H S k,f y ∂W)/W.real (physicalFirstSign F H S k))^2≤C:=by
  rw [physical_first_union F H S sc k]
  apply monotone_conditional_square W _ (fun n=>physical_signed_meas F H S ne ck continuous_const) _ f I cp P
  intro i j ij z hz
  exact ⟨hz.1,fun t ht=>(hz.2 t ht).trans (by change (i:ℝ)≤j;exact_mod_cast ij)⟩

#print axioms physical_first_square
end KiwiLean.R033
