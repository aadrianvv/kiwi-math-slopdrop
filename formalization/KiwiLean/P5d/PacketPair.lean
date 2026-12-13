import KiwiLean.P5d.SmoothBudget
import KiwiLean.P5d.SmoothTest
import KiwiLean.P5d.HaarGaussian

/-! Aggregated letters at each dyadic scale. In the Gaussian reference
law, the total and the detail of two adjacent packets are independent
copies of the next-scale letter. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory ProbabilityTheory Finset KiwiLean.P5d.Haar
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {j d : ℕ}

def tensor (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) : ProbabilityMeasure (X × Y) :=
  ⟨(P : Measure X).prod (Q : Measure Y),inferInstance⟩

def rowLaw (P : ProbabilityMeasure X) (j : ℕ) : ProbabilityMeasure (Row j X) :=
  ⟨iid j (P : Measure X),inferInstance⟩

def nodeLaw (P : ProbabilityMeasure (VectorD d)) (j : ℕ) : ProbabilityMeasure (VectorD d) :=
  ⟨(iid j (P : Measure (VectorD d))).map (fun x ↦ ∑ i, x i),inferInstance⟩

theorem nodeLaw_zero (P : ProbabilityMeasure (VectorD d)) : nodeLaw P 0 = P := by
  apply Subtype.ext
  change (iid 0 (P : Measure (VectorD d))).map (fun x ↦ ∑ i, x i) = _
  have hs : (fun x : Coeff 0 d ↦ ∑ i, x i) = Function.eval (0 : Idx 0) := by
    funext x
    let _ : Unique (Idx 0) := inferInstanceAs (Unique (Fin 1))
    exact Fintype.sum_unique x
  rw [hs]
  exact (measurePreserving_eval (fun _ : Idx 0 ↦ (P : Measure (VectorD d))) 0).map_eq

theorem nodeLaw_succ (P : ProbabilityMeasure (VectorD d)) (j : ℕ) :
    (nodeLaw P (j+1) : Measure (VectorD d)) =
      (tensor (nodeLaw P j) (nodeLaw P j) : Measure (VectorD d × VectorD d)).map
        (fun p ↦ p.1 + p.2) := by
  let μ := (P : Measure (VectorD d))
  let s (x : Coeff j d) := ∑ i, x i
  have hs : Measurable s := measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i)
  have he : (fun x : Coeff (j+1) d ↦ ∑ i, x i) =
      (fun p : VectorD d × VectorD d ↦ p.1 + p.2) ∘
        (Prod.map s s ∘ split j (VectorD d)) := by
    funext x
    rw [← (pair j).sum_comp x,Fintype.sum_sum_type]
    rfl
  change (iid (j+1) μ).map (fun x ↦ ∑ i, x i) =
    (((iid j μ).map s).prod ((iid j μ).map s)).map _
  have hm : Measurable (fun p : VectorD d × VectorD d ↦ p.1 + p.2) :=
    measurable_fst.add measurable_snd
  rw [he,Measure.map_prod_map _ _ hs hs,← (split_preserving j μ).map_eq,
    Measure.map_map (hs.prodMap hs) (split j _).measurable,
    Measure.map_map hm
      ((hs.prodMap hs).comp (split j _).measurable)]

abbrev VPair (d : ℕ) := VectorD d × VectorD d

def both (p : VPair d) : VPair d := (p.1+p.2,p.1-p.2)

theorem both_measurable (d : ℕ) : Measurable (both (d := d)) :=
  (measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)

def coupled (P : ProbabilityMeasure (VectorD d)) (j : ℕ) : ProbabilityMeasure (VPair d) :=
  ⟨(tensor (nodeLaw P j) (nodeLaw P j) : Measure (VPair d)).map both,inferInstance⟩

def fresh (P G : ProbabilityMeasure (VectorD d)) (j : ℕ) : ProbabilityMeasure (VPair d) :=
  tensor (nodeLaw P (j+1)) (nodeLaw G (j+1))

theorem coupled_fst (P : ProbabilityMeasure (VectorD d)) (j : ℕ) :
    (coupled P j : Measure (VPair d)).map Prod.fst = nodeLaw P (j+1) := by
  rw [nodeLaw_succ]
  exact Measure.map_map measurable_fst (both_measurable d)

theorem fresh_fst (P G : ProbabilityMeasure (VectorD d)) (j : ℕ) :
    (fresh P G j : Measure (VPair d)).map Prod.fst = nodeLaw P (j+1) :=
  (measurePreserving_fst (μ := (nodeLaw P (j+1) : Measure (VectorD d)))
    (ν := (nodeLaw G (j+1) : Measure (VectorD d)))).map_eq

def twice (d : ℕ) : VectorD d →L[ℝ] VectorD d :=
  Real.sqrt 2 • ContinuousLinearMap.id ℝ (VectorD d)

private theorem paired {P : ProbabilityMeasure (VectorD d)}
    (hp : CenteredLaw (P : Measure (VectorD d))) :
    (tensor P P : Measure (VPair d)).map both =
      ((P : Measure (VectorD d)).map (twice d)).prod
        ((P : Measure (VectorD d)).map (twice d)) := by
  let μ := (P : Measure (VectorD d))
  have he : both (d := d) = Prod.map (twice d) (twice d) ∘ mix := by
    funext p
    have hc : ∀ v : VectorD d, twice d ((Real.sqrt 2)⁻¹ • v) = v := by
      intro v
      change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • v) = v
      rw [smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
    exact Prod.ext (hc (p.1+p.2)).symm (hc (p.1-p.2)).symm
  have hm := (twice d).continuous.measurable
  change (μ.prod μ).map both = (μ.map _).prod (μ.map _)
  rw [he,← Measure.map_map (hm.prodMap hm) mix_measurable,hp.mix_preserving.map_eq,
    Measure.map_prod_map _ _ hm hm]

theorem gaussian_nodes {G : ProbabilityMeasure (VectorD d)}
    (hg : CenteredLaw (G : Measure (VectorD d))) (j : ℕ) :
    CenteredLaw (nodeLaw G j : Measure (VectorD d)) ∧ coupled G j = fresh G G j := by
  have hh (n : ℕ) (h : CenteredLaw (nodeLaw G n : Measure (VectorD d))) :
      (nodeLaw G (n+1) : Measure (VectorD d)) =
        (nodeLaw G n : Measure (VectorD d)).map (twice d) := by
    rw [← coupled_fst]
    change ((tensor (nodeLaw G n) (nodeLaw G n) : Measure (VPair d)).map both).map
      Prod.fst = _
    rw [paired h,Measure.map_fst_prod,measure_univ,one_smul]
  have hc : CenteredLaw (nodeLaw G j : Measure (VectorD d)) := by
    induction j with
    | zero => rwa [nodeLaw_zero]
    | succ j ih =>
      rw [hh j ih]
      exact ih.linear _
  refine ⟨hc,?_⟩
  apply Subtype.ext
  change (tensor (nodeLaw G j) (nodeLaw G j) : Measure (VPair d)).map both =
    (nodeLaw G (j+1) : Measure (VectorD d)).prod (nodeLaw G (j+1) : Measure (VectorD d))
  rw [paired hc,hh j hc]

theorem centered_step (S : Matrix (Fin d) (Fin d) ℝ) :
    CenteredLaw (stepLaw S : Measure (VectorD d)) :=
  fun L ↦ ⟨_,(step_matching S L).map_eq⟩

#print axioms nodeLaw_succ
#print axioms gaussian_nodes
end
end KiwiLean.P5d.Hybrid
