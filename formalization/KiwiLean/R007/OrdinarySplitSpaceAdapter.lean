import KiwiLean.R007.OrdinaryPhysicalFloor
import KiwiLean.R007.OrdinaryActualEscape

/-! Transport the actual sampler and retained integer error from the split
three-coordinate experiment to the form of the native central-to-full floor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open KiwiLean.R007.Switch.Low KiwiLean.R007.Switch.Low.Sharp KiwiLean.R007.BlockFourier
open KiwiLean.R007.BlockFourier.Temperature KiwiLean.R007.Switch
open scoped ENNReal Topology

def splitAssocSampler {Ω X:Type}[MeasurableSpace Ω][MeasurableSpace X]{d:ℕ}
    (F:(Ω×Ω)×X→ArrayPair d):Ω×(Ω×X)→ArrayPair d :=
  F ∘ (MeasurableEquiv.prodAssoc : ((Ω×Ω)×X) ≃ᵐ Ω×(Ω×X)).symm

theorem split_assoc_law {Ω X:Type}[MeasurableSpace Ω][MeasurableSpace X]
    (P:Measure Ω)[IsProbabilityMeasure P](V:Measure X)[IsProbabilityMeasure V]
    {M:ℝ}(mp:0<M){d:ℕ}(F:(Ω×Ω)×X→ArrayPair d)
    (lawF:MeasurePreserving F ((P.prod P).prod V) (pairLaw (boltzTilt M mp) d)):
    MeasurePreserving (splitAssocSampler F) (P.prod (P.prod V)) (pairLaw (boltzTilt M mp) d):=
  lawF.comp (measurePreserving_prodAssoc P P V).symm

theorem split_assoc_real_preimage {Ω X:Type}[MeasurableSpace Ω][MeasurableSpace X]
    (P:Measure Ω)[IsProbabilityMeasure P](V:Measure X)[IsProbabilityMeasure V]
    (A:Set Ω)(s:Set ((Ω×Ω)×X)):
    ((P.restrict A).prod (P.prod V)).real
       ((MeasurableEquiv.prodAssoc : ((Ω×Ω)×X) ≃ᵐ Ω×(Ω×X)).symm ⁻¹' s) =
      (((P.restrict A).prod P).prod V).real s :=by
  let e : ((Ω×Ω)×X) ≃ᵐ Ω×(Ω×X) := MeasurableEquiv.prodAssoc
  have H := (measurePreserving_prodAssoc (P.restrict A) P V).symm
  unfold Measure.real
  congr 1
  rw [←H.map_eq, e.symm.measurableEmbedding.map_apply]

theorem split_middle_bad_subset {Ω X:Type}[MeasurableSpace Ω][MeasurableSpace X]
    {d K H:ℕ}(Kp:0<K)(Hd:H≤d){M:ℝ}(Mp:0<M)(η w:ℝ)
    (F:(Ω×Ω)×X→ArrayPair d)(U:ℝ→Ω→ℝ):
    {z:Ω×(Ω×X)|∃k:CentralIndex K H,
      w*exp (-η*endDepth (log ((d:ℝ)+1)) (log (k.val:ℝ))) <
        |physicalMiddleRead M (splitAssocSampler F) k z-U (log (k.val:ℝ)) z.1|}
     ⊆ (MeasurableEquiv.prodAssoc : ((Ω×Ω)×X) ≃ᵐ Ω×(Ω×X)).symm ⁻¹'
        integerCouplingBad d η w (actualUnscaledSign M F)
          (fun y z=>U (log y) z.1.1) :=by
  intro z hz
  obtain ⟨k,hk⟩:=hz
  have kpos:0<k.val:=Kp.trans_le k.property.1
  have sqp:0<sqrt (k.val:ℝ):=by positivity
  let e : ((Ω×Ω)×X) ≃ᵐ Ω×(Ω×X) := MeasurableEquiv.prodAssoc
  have read: sqrt (k.val:ℝ)*physicalMiddleRead M (splitAssocSampler F) k z =
      actualUnscaledSign M F k.val (e.symm z):=by
    unfold physicalMiddleRead actualUnscaledSign splitAssocSampler
    change sqrt (k.val:ℝ)*(-rdgap k.val (F (e.symm z))/(2*M*sqrt (k.val:ℝ))) =
      -rdgap k.val (F (e.symm z))/(2*M)
    field_simp [Mp.ne',sqp.ne']
  have hp:=mul_lt_mul_of_pos_left hk sqp
  rw [←abs_of_pos sqp,←abs_mul, mul_sub,read,abs_sub_comm] at hp
  rw [abs_of_pos sqp,←mul_assoc] at hp
  exact ⟨k.val,by omega,by omega,hp⟩

theorem split_middle_tail_price {Ω X:Type}[MeasurableSpace Ω][MeasurableSpace X]
    (P:Measure Ω)[IsProbabilityMeasure P](V:Measure X)[IsProbabilityMeasure V]
    (A:Set Ω){d K H:ℕ}(Kp:0<K)(Hd:H≤d){M:ℝ}(Mp:0<M)(η w:ℝ)
    (F:(Ω×Ω)×X→ArrayPair d)(U:ℝ→Ω→ℝ){C:ℝ}
    (price:(((P.restrict A).prod P).prod V).real
      (integerCouplingBad d η w (actualUnscaledSign M F) (fun y z=>U (log y) z.1.1))≤C):
    ((P.restrict A).prod (P.prod V)).real
      {z:Ω×(Ω×X)|∃k:CentralIndex K H,
        w*exp (-η*endDepth (log ((d:ℝ)+1)) (log (k.val:ℝ))) <
          |physicalMiddleRead M (splitAssocSampler F) k z-U (log (k.val:ℝ)) z.1|}≤C:=by
  apply (measureReal_mono (split_middle_bad_subset Kp Hd Mp η w F U)
    (measure_ne_top _ _)).trans
  rw [split_assoc_real_preimage P V A];exact price

#print axioms split_assoc_law
#print axioms split_middle_tail_price
end KiwiLean.R007.Gaussian
