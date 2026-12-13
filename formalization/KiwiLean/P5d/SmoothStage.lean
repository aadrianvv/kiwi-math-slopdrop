import KiwiLean.P5d.SmoothInsert
import KiwiLean.P5d.ResamplePi

/-! Noisy level hybrids. Each active index supplies a coupled pair
(total, detail), while each inactive index supplies the same total
and an independent reference detail. Their total marginals agree. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset KiwiLean.P5d.Haar
noncomputable section

variable {I X : Type} [Fintype I] [MeasurableSpace X] {M : ℝ}

def independent (P : I → ProbabilityMeasure X) : ProbabilityMeasure (I → X) := by
  let _ (i : I) : IsProbabilityMeasure (P i : Measure X) := (P i).prop
  exact ⟨Measure.pi (fun i ↦ (P i : Measure X)),inferInstance⟩

theorem Test.exchange [DecidableEq I] {F : (I → X) → ℝ} (h : Test M F)
    (P : I → ProbabilityMeasure X) (i : I) (Q : ProbabilityMeasure X) :
    avg (independent (Function.update P i Q)) F =
      avg (independent P) (fun w ↦ avg Q (fun x ↦ F (Function.update w i x))) := by
  exact integral_replaceCoord P i Q F (h.int (independent (Function.update P i Q) :
    Measure (I → X)))

omit [Fintype I] in
theorem Test.frozen [DecidableEq I] {F : (I → X) → ℝ} (h : Test M F)
    (i : I) (Q : ProbabilityMeasure X) :
    Test M (fun w ↦ avg Q (fun x ↦ F (Function.update w i x))) :=
  (h.comp (show Measurable (replaceCoord (E := X) i) from measurable_update')).right Q

variable {m d k j : ℕ} {P G : ProbabilityMeasure (VectorD d)}

def sources (P G : ProbabilityMeasure (VectorD d)) (j : ℕ)
    (s : Finset (Idx m)) (i : Idx m) :=
  if i ∈ s then coupled P j else fresh P G j

def addNoise (k : ℕ) (p : Row m (VPair d) × Coeff (m+1) d) :=
  collect p.1 + (k:ℝ)^20 • p.2

theorem addNoise_measurable (k m d : ℕ) :
    Measurable (addNoise (m := m) (d := d) k) :=
  ((collect_measurable d m).comp measurable_fst).add (measurable_snd.const_smul ((k:ℝ)^20))

def stage (P G : ProbabilityMeasure (VectorD d)) (k j : ℕ)
    (s : Finset (Idx m)) : ProbabilityMeasure (Coeff (m+1) d) :=
  ⟨(tensor (independent (sources P G j s)) (rowLaw G (m+1)) :
    Measure (Row m (VPair d) × Coeff (m+1) d)).map (addNoise k),inferInstance⟩

theorem stage_avg {F : Coeff (m+1) d → ℝ} (h : Test M F)
    (P G : ProbabilityMeasure (VectorD d)) (k j : ℕ) (s : Finset (Idx m)) :
    avg (stage P G k j s) F =
      avg (independent (sources P G j s)) (blur G k F ∘ collect) := by
  have he : MeasurePreserving (addNoise k)
      (tensor (independent (sources P G j s)) (rowLaw G (m+1)) :
        Measure (Row m (VPair d) × Coeff (m+1) d))
      (stage P G k j s : Measure (Coeff (m+1) d)) := ⟨addNoise_measurable _ _ _,rfl⟩
  rw [h.avg_map he]
  exact (h.comp he.measurable).tensor_eq _ _

theorem stage_cut {F : Coeff (m+1) d → ℝ} (h : Test M F)
    (P G : ProbabilityMeasure (VectorD d)) (k j : ℕ)
    (s : Finset (Idx m)) (i : Idx m) :
    avg (stage P G k j s) F =
      avg (independent (sources P G j s)) (fun w ↦
        avg (sources P G j s i) (blur G k F ∘ expose w i)) := by
  rw [stage_avg h]
  have hh := ((h.blur G k).comp (collect_measurable d m)).exchange
    (sources P G j s) i (sources P G j s i)
  rw [Function.update_eq_self] at hh
  exact hh

theorem stage_erase {F : Coeff (m+1) d → ℝ} (h : Test M F)
    (P G : ProbabilityMeasure (VectorD d)) (k j : ℕ)
    (s : Finset (Idx m)) (i : Idx m) :
    avg (stage P G k j (s.erase i)) F =
      avg (independent (sources P G j s)) (fun w ↦
        avg (fresh P G j) (blur G k F ∘ expose w i)) := by
  have he : sources P G j (s.erase i) =
      Function.update (sources P G j s) i (fresh P G j) := by
    funext l
    by_cases hl : l = i
    · simp [hl,sources]
    · simp [sources,hl]
  rw [stage_avg h,he]
  exact ((h.blur G k).comp (collect_measurable d m)).exchange _ i _

def overhead (k : ℕ) := (1+loss k)^3-1

theorem overhead_nonneg (k : ℕ) : 0 ≤ overhead k :=
  sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (loss_nonneg k)))

theorem stage_edge (hc : Smooth.LocalPrice P G k) (hm : m ≤ k) (hj : j+1 ≤ k)
    (hG : CenteredLaw (G : Measure (VectorD d))) (s : Finset (Idx m)) (i : Idx m)
    (hi : i ∈ s) :
    Edge ((2:ℝ)^k) (overhead k) (3*tail k) (odd i)
      (stage P G k j s) (stage P G k j (s.erase i)) := by
  have hi' : sources P G j s i = coupled P j := ite_eq_left hi
  constructor
  · intro F h
    rw [stage_cut h P G k j s i,hi',stage_erase h,
      show 1+overhead k = (1+loss k)^3 by unfold overhead; ring]
    have hu := (h.blur G k).comp (collect_measurable d m)
    exact avg_near _ (hu.frozen i (coupled P j)) (hu.frozen i (fresh P G j))
      (fun w ↦ pair_near hc hj hG h (expose_node w i hm))
  · intro F h he
    rw [stage_cut h P G k j s i,hi',stage_erase h]
    apply congrArg (avg (independent (sources P G j s)))
    funext w
    let H := blur G k F ∘ expose w i
    let A (x : VectorD d) := H (x,0)
    have hA : Test ((2:ℝ)^k) A :=
      ((h.blur G k).comp (expose_measurable w i)).comp (measurable_id.prodMk measurable_const)
    have hh : H = A ∘ Prod.fst := by
      funext p
      exact blur_irrelevant he G k _ _ (expose_avoid w i rfl)
    change avg _ H = avg _ H
    rw [hh]
    have hu : MeasurePreserving Prod.fst (coupled P j : Measure (VPair d))
        (nodeLaw P (j+1) : Measure (VectorD d)) := ⟨measurable_fst,coupled_fst _ _⟩
    have hv : MeasurePreserving Prod.fst (fresh P G j : Measure (VPair d))
        (nodeLaw P (j+1) : Measure (VectorD d)) := ⟨measurable_fst,fresh_fst _ _ _⟩
    exact (hA.avg_map hu).symm.trans (hA.avg_map hv)

#print axioms stage_edge
end
end KiwiLean.P5d.Hybrid
