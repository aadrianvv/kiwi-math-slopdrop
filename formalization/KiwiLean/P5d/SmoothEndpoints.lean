import KiwiLean.P5d.SmoothLayout

/-! A complete level of fresh details leaves precisely the next
coarser experiment, with independent Gaussian rows outside it. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset KiwiLean.P5d.Haar
noncomputable section

variable {m d k j : ℕ} {P G : ProbabilityMeasure (VectorD d)} {M : ℝ}

def experiment (P G : ProbabilityMeasure (VectorD d)) (k j : ℕ) (F : Coeff m d → ℝ) :=
  avg (rowLaw (nodeLaw P j) m) (blur G k F ∘ raw d m)

theorem experiment_nonneg {F : Coeff m d → ℝ} (h : Test M F)
    (P G : ProbabilityMeasure (VectorD d)) (k j : ℕ) :
    0 ≤ experiment P G k j F :=
  ((h.blur G k).comp (raw_measurable d m)).avg_nonneg _

theorem experiment_full {F : Coeff (m+1) d → ℝ} (h : Test M F)
    (P G : ProbabilityMeasure (VectorD d)) (k j : ℕ) :
    avg (stage P G k j univ) F = experiment P G k j F := by
  have he : sources P G j (univ : Finset (Idx m)) = fun _ ↦ coupled P j := by
    funext i
    exact ite_eq_left (mem_univ i)
  rw [stage_avg h,he]
  change avg (rowLaw (coupled P j) m) (blur G k F ∘ collect) = _
  rw [((h.blur G k).comp (collect_measurable d m)).coupled_rows]
  rfl

theorem Test.of_eq {X : Type} [MeasurableSpace X] {f g : X → ℝ} (h : Test M f)
    (he : f = g) : Test M g := he ▸ h

def layout (k : ℕ) (F : Coeff (m+1) d → ℝ)
    (p : (Coeff m d × Coeff m d) × (Coeff m d × Coeff m d)) :=
  F (merge (raw d m p.1.1 + (k:ℝ)^20 • p.2.1) (p.1.2 + (k:ℝ)^20 • p.2.2))

theorem layout_test {F : Coeff (m+1) d → ℝ} (h : Test M F) (k : ℕ) :
    Test M (layout k F) :=
  h.comp ((merge_measurable _ m).comp
    ((((raw_measurable d m).comp measurable_fst.fst).add
      (measurable_snd.fst.const_smul ((k:ℝ)^20))).prodMk
      (measurable_fst.snd.add (measurable_snd.snd.const_smul ((k:ℝ)^20)))))

theorem empty_test {F : Coeff (m+1) d → ℝ} (h : Test M F)
    (P G : ProbabilityMeasure (VectorD d)) (k j : ℕ) :
    Test M (fun p : Coeff m d × Coeff m d ↦
      experiment P G k (j+1) (fun x ↦ F (merge x (p.1 + (k:ℝ)^20 • p.2)))) :=
  ((layout_test h k).comp rotateRows_measurable).right
    (tensor (rowLaw (nodeLaw P (j+1)) m) (rowLaw G m)) |>.of_eq (by
      funext p
      let g (x : Coeff m d × Coeff m d) := layout k F (rotateRows (p,x))
      have ht : Test M g := ((layout_test h k).comp rotateRows_measurable).comp
        (measurable_const.prodMk measurable_id)
      exact ht.tensor_eq _ _)

private theorem merge_add (x y a b : Coeff m d) (r : ℝ) :
    merge x y + r • merge a b = merge (x + r • a) (y + r • b) := by
  funext i
  rcases parity i with h|h
  · rw [h,Pi.add_apply,Pi.smul_apply,merge_even,merge_even,merge_even]
    rfl
  · rw [h,Pi.add_apply,Pi.smul_apply,merge_odd,merge_odd,merge_odd]
    rfl

theorem experiment_empty {F : Coeff (m+1) d → ℝ} (h : Test M F)
    (P G : ProbabilityMeasure (VectorD d)) (k j : ℕ) :
    avg (stage P G k j ∅) F =
      avg (tensor (rowLaw (nodeLaw G (j+1)) m) (rowLaw G m))
        (fun p ↦ experiment P G k (j+1) (fun x ↦ F (merge x (p.1 + (k:ℝ)^20 • p.2)))) := by
  have he : sources P G j (∅ : Finset (Idx m)) = fun _ ↦ fresh P G j := by
    funext i
    exact ite_eq_right (notMem_empty i)
  rw [stage_avg h,he]
  change avg (rowLaw (tensor (nodeLaw P (j+1)) (nodeLaw G (j+1))) m)
    (blur G k F ∘ collect) = _
  rw [((h.blur G k).comp (collect_measurable d m)).product_rows]
  let A := rowLaw (nodeLaw P (j+1)) m
  let B := rowLaw (nodeLaw G (j+1)) m
  let C := rowLaw G m
  trans avg (tensor (tensor A B) (tensor C C)) (layout k F)
  · rw [(layout_test h k).tensor_eq]
    apply congrArg (avg (tensor A B))
    funext p
    let x := merge (raw d m p.1) p.2
    have hu : Test M (fun z : Coeff (m+1) d ↦ F (x + (k:ℝ)^20 • z)) :=
      h.comp (measurable_const.add (measurable_id.const_smul ((k:ℝ)^20)))
    change avg (rowLaw G (m+1)) (fun z ↦ F (x + (k:ℝ)^20 • z)) = _
    rw [hu.split_rows]
    apply congrArg (avg (tensor C C))
    funext z
    unfold layout x
    rw [merge_add]
  · rw [(layout_test h k).rotate,((layout_test h k).comp rotateRows_measurable).tensor_eq]
    apply congrArg (avg (tensor B C))
    funext p
    have ht : Test M (fun x : Coeff m d × Coeff m d ↦ layout k F (rotateRows (p,x))) :=
      ((layout_test h k).comp rotateRows_measurable).comp (measurable_const.prodMk measurable_id)
    exact ht.tensor_eq A C

theorem stage_gaussian (hg : CenteredLaw (G : Measure (VectorD d))) (m k j : ℕ) :
    stage G G k j (univ : Finset (Idx m)) = stage G G k j (∅ : Finset (Idx m)) := by
  have he : sources G G j (univ : Finset (Idx m)) = sources G G j ∅ := by
    funext i
    simp [sources,(gaussian_nodes hg j).2]
  apply Subtype.ext
  exact congrArg (fun A : Idx m → ProbabilityMeasure (VPair d) ↦
    (tensor (independent A) (rowLaw G (m+1)) :
      Measure (Row m (VPair d) × Coeff (m+1) d)).map (addNoise k)) he

#print axioms experiment_full
#print axioms experiment_empty
end
end KiwiLean.P5d.Hybrid
