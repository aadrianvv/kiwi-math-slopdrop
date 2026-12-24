import KiwiLean.S0006.GaussianGramLaw
import KiwiLean.S0006.AngularFullRank
import KiwiLean.S0006.GramJoint

/-! A single finite coupling of directions, physical iid slopes, and
independent chi radii. Its Gaussian comparison has the exact integrated
inverse-chi distribution, with no conditioned-on-data assumptions. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Matrix
open scoped ENNReal BigOperators Matrix
set_option linter.unusedSectionVars false
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

abbrev GramSample (I J : Type*) [Fintype I] :=
  (J → EuclideanSpace ℝ I) × (J → ℝ × ℝ)

noncomputable def gramCoupling (I J : Type*) [Fintype I] [Fintype J] (μ : Measure ℝ) :
    Measure (GramSample I J) :=
  (gaussDirectionColumns I J).prod (Measure.pi (fun _ : J => μ.prod (chiSquaredLaw (Fintype.card I))))

instance gramCoupling_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (gramCoupling I J μ) := by
  unfold gramCoupling; infer_instance

noncomputable def slopeCoordinates (p : GramSample I J) : J→ℝ := fun i=>(p.2 i).1
noncomputable def chiCoordinates (p : GramSample I J) : J→ℝ := fun i=>(p.2 i).2
noncomputable def coupledGauss (p : GramSample I J) : J→EuclideanSpace ℝ I :=
  rebuildGauss (p.1,chiCoordinates p)

theorem gramCoupling_split (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : GramSample I J => (p.1,(slopeCoordinates p,chiCoordinates p)))
      (gramCoupling I J μ) ((gaussDirectionColumns I J).prod
        ((Measure.pi (fun _ : J=>μ)).prod (chiRadiusSqColumns I J))) :=
  (MeasurePreserving.id _).prod (measurePreserving_arrowProdEquivProdArrow ℝ ℝ J
    (fun _ => μ) (fun _ => chiSquaredLaw (Fintype.card I)))

theorem gramCoupling_direction_slope (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : GramSample I J => (p.1,slopeCoordinates p))
      (gramCoupling I J μ) ((gaussDirectionColumns I J).prod (Measure.pi (fun _ : J=>μ))) :=
  ((MeasurePreserving.id _).prod (measurePreserving_fst (ν:=chiRadiusSqColumns I J))).comp
    (gramCoupling_split μ)

theorem gramCoupling_gaussian_slope (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : GramSample I J => (slopeCoordinates p,coupledGauss p))
      (gramCoupling I J μ) ((Measure.pi (fun _ : J=>μ)).prod (gaussianColumns I J)) := by
  let W := gaussDirectionColumns I J
  let V := chiRadiusSqColumns I J
  let H := Measure.pi (fun _ : J=>μ)
  have h1 := ((MeasurePreserving.id W).prod (Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap (H.prod V) (V.prod H))).comp (gramCoupling_split (I:=I) (J:=J) μ)
  have h2 := (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc W V H)).comp h1
  have hG : MeasurePreserving (rebuildGauss (I:=I) (J:=J)) (W.prod V) (gaussianColumns I J) :=
    ⟨rebuildGauss_measurable,gaussianColumns_reconstruction⟩
  have h3 := (hG.prod (MeasurePreserving.id H)).comp h2
  exact Measure.measurePreserving_swap.comp h3

theorem map_prod_slices_eq {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (ρ : Measure A) (μ : Measure B) [SFinite μ]
    (ν : Measure C) [SFinite ν] (f : A×B→D) (g : A×C→D)
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ a, μ.map (fun b=>f (a,b))=ν.map (fun c=>g (a,c))) :
    (ρ.prod μ).map f=(ρ.prod ν).map g := by
  ext s hs
  rw [Measure.map_apply hf hs,Measure.map_apply hg hs,Measure.prod_apply (hf hs),Measure.prod_apply (hg hs)]
  apply lintegral_congr
  intro a
  rw [show Prod.mk a ⁻¹' f ⁻¹' s = (fun b => f (a,b)) ⁻¹' s by ext b; rfl,
    show Prod.mk a ⁻¹' g ⁻¹' s = (fun c => g (a,c)) ⁻¹' s by ext c; rfl]
  have e := congrArg (fun M : Measure D => M s) (he a)
  have hfa : Measurable (fun b : B => f (a,b)) := hf.comp (measurable_const.prodMk measurable_id)
  have hga : Measurable (fun c : C => g (a,c)) := hg.comp (measurable_const.prodMk measurable_id)
  calc _ = (μ.map (fun b => f (a,b))) s := (Measure.map_apply hfa hs).symm
       _ = (ν.map (fun c => g (a,c))) s := e
       _ = _ := Measure.map_apply hga hs

theorem gramCoupling_inverseChi_law {k : ℕ} (hk : k<Fintype.card I) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (gramCoupling I (Fin (k+1)) μ).map (fun p => inverseGramQ (coupledGauss p) (slopeCoordinates p)) =
      ((Measure.pi (fun _ : Fin (k+1) => μ)).prod (chiSquaredLaw (Fintype.card I-k:ℕ))).map
        (fun p => ‖toLp 2 p.1‖^2 * p.2⁻¹) := by
  let J := Fin (k+1)
  let d := Fintype.card I-k
  let : IsProbabilityMeasure (chiSquaredLaw d) := isProbabilityMeasure_gammaMeasure
    (by change 0<(d:ℝ)/2; exact div_pos (Nat.cast_pos.mpr (by dsimp [d]; omega)) (by norm_num)) (by norm_num)
  let G := gaussianColumns I J
  let H := Measure.pi (fun _ : J => μ)
  let f := fun p : (J→ℝ)×(J→EuclideanSpace ℝ I) => inverseGramQ p.2 p.1
  have mf : Measurable f := measurable_inverseGramQ_joint.comp measurable_swap
  have mp := gramCoupling_gaussian_slope (I:=I) (J:=J) μ
  change (gramCoupling I J μ).map (f ∘ fun p => (slopeCoordinates p,coupledGauss p)) = _
  rw [← Measure.map_map mf mp.measurable,mp.map_eq]
  apply map_prod_slices_eq H G (chiSquaredLaw d) f _ mf (by fun_prop)
  intro h
  exact gaussian_inverseGramQ_law hk (toLp 2 h)

/-- The same law indexed by the actual sample size (not its predecessor). -/
theorem gramCoupling_inverseChi_law_nat (l : ℕ) (hl : 0<l) (hlm : l≤Fintype.card I)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (gramCoupling I (Fin l) μ).map (fun p => inverseGramQ (coupledGauss p) (slopeCoordinates p)) =
      ((Measure.pi (fun _ : Fin l => μ)).prod (chiSquaredLaw (Fintype.card I+1-l:ℕ))).map
        (fun p => ‖toLp 2 p.1‖^2 * p.2⁻¹) := by
  cases l with
  | zero => omega
  | succ k =>
    rw [show Fintype.card I+1-(k+1)=Fintype.card I-k by omega]
    exact gramCoupling_inverseChi_law (by omega) μ

end KiwiLean.S0006
#print axioms KiwiLean.S0006.gramCoupling_inverseChi_law
