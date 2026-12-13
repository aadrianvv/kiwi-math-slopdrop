import KiwiLean.P5d.SmoothStage

/-! Permuting the four independent rows in the product experiment:
child totals, independent details, ancestral noise, fresh noise. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory KiwiLean.P5d.Haar
noncomputable section

variable {X Y Z U : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace U] {M : ℝ}

def rotateRows (p : (Y × U) × (X × Z)) : (X × Y) × (Z × U) :=
  ((p.2.1,p.1.1),(p.2.2,p.1.2))

theorem rotateRows_measurable :
    Measurable (rotateRows (X := X) (Y := Y) (Z := Z) (U := U)) :=
  (measurable_snd.fst.prodMk measurable_fst.fst).prodMk
    (measurable_snd.snd.prodMk measurable_fst.snd)

theorem Test.rotate {F : (X × Y) × (Z × U) → ℝ} (h : Test M F)
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y)
    (R : ProbabilityMeasure Z) (S : ProbabilityMeasure U) :
    avg (tensor (tensor P Q) (tensor R S)) F =
      avg (tensor (tensor Q S) (tensor P R)) (F ∘ rotateRows) := by
  have hg := h.comp rotateRows_measurable
  rw [h.tensor_eq,hg.tensor_eq,(h.right _).tensor_symm,(hg.right _).tensor_eq]
  apply congrArg (avg Q)
  funext y
  let L : (X × U) × Z → ℝ := fun p ↦ F ((p.1.1,y),(p.2,p.1.2))
  have hl : Test M L := h.comp ((measurable_fst.fst.prodMk measurable_const).prodMk
    (measurable_snd.prodMk measurable_fst.snd))
  trans avg (tensor P S) (fun p ↦ avg R (fun z ↦ L (p,z)))
  · rw [(hl.right _).tensor_eq]
    apply congrArg (avg P)
    funext x
    have hh : Test M (fun p : Z × U ↦ F ((x,y),p)) :=
      h.comp (measurable_const.prodMk measurable_id)
    exact hh.tensor_symm R S
  · rw [(hl.right _).tensor_symm]
    apply congrArg (avg S)
    funext u
    have hh : Test M (fun p : X × Z ↦ F (rotateRows ((y,u),p))) :=
      hg.comp (measurable_const.prodMk measurable_id)
    exact (hh.tensor_eq P R).symm

variable {m d : ℕ}

theorem Test.split_rows {F : Coeff (m+1) d → ℝ} (h : Test M F)
    (P : ProbabilityMeasure (VectorD d)) :
    avg (rowLaw P (m+1)) F =
      avg (tensor (rowLaw P m) (rowLaw P m)) (fun p ↦ F (merge p.1 p.2)) := by
  have hp : MeasurePreserving (split m (VectorD d)).symm
      (tensor (rowLaw P m) (rowLaw P m) : Measure (Coeff m d × Coeff m d))
      (rowLaw P (m+1) : Measure (Coeff (m+1) d)) :=
    (split_preserving m (P : Measure (VectorD d))).symm
  exact h.avg_map hp

theorem Test.product_rows {F : Row m (VPair d) → ℝ} (h : Test M F)
    (P Q : ProbabilityMeasure (VectorD d)) :
    avg (rowLaw (tensor P Q) m) F =
      avg (tensor (rowLaw P m) (rowLaw Q m)) (fun p ↦ F (fun i ↦ (p.1 i,p.2 i))) := by
  have hp := measurePreserving_arrowProdEquivProdArrow (VectorD d) (VectorD d)
    (Idx m) (fun _ ↦ (P : Measure (VectorD d))) (fun _ ↦ (Q : Measure (VectorD d)))
  exact h.avg_map (P := tensor (rowLaw P m) (rowLaw Q m)) (Q := rowLaw (tensor P Q) m)
    hp.symm

theorem Test.coupled_rows {F : Row m (VPair d) → ℝ} (h : Test M F)
    (P : ProbabilityMeasure (VectorD d)) (j : ℕ) :
    avg (rowLaw (coupled P j) m) F =
      avg (rowLaw (nodeLaw P j) (m+1))
        (fun x ↦ F (fun i ↦ both (x (even i),x (odd i)))) := by
  let A := nodeLaw P j
  let μ := (A : Measure (VectorD d))
  let B (x : Row m (VPair d)) := fun i ↦ both (x i)
  have he : MeasurePreserving B (rowLaw (tensor A A) m : Measure (Row m (VPair d)))
      (rowLaw (coupled P j) m : Measure (Row m (VPair d))) :=
    measurePreserving_pi (fun _ : Idx m ↦ μ.prod μ) (fun _ ↦ (μ.prod μ).map both)
      (f := fun _ ↦ both) (fun _ ↦ ⟨both_measurable d,rfl⟩)
  have hp := measurePreserving_arrowProdEquivProdArrow (VectorD d) (VectorD d)
    (Idx m) (fun _ ↦ μ) (fun _ ↦ μ)
  have hh : MeasurePreserving (fun x : Coeff (m+1) d ↦
      fun i : Idx m ↦ both (x (even i),x (odd i)))
      (rowLaw (nodeLaw P j) (m+1) : Measure (Coeff (m+1) d))
      (rowLaw (coupled P j) m : Measure (Row m (VPair d))) :=
    he.comp (hp.symm.comp (split_preserving m μ))
  exact h.avg_map hh

#print axioms Test.rotate
#print axioms Test.coupled_rows
end
end KiwiLean.P5d.Hybrid
