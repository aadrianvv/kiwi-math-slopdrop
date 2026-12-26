import KiwiLean.R033.DriftCylinder

/-! Conditional decisions on one compact disk for a translated coefficient law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



theorem second_single_disk (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (μ : ℝ) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    {r ε : ℝ} (rp : 0 < r) (r1 : r < 1) (ep : 0 < ε) :
    ∃ (m : ℕ) (S : Set (Fin (m+1) → ℝ)), MeasurableSet S ∧
    ∀ᶠ n in atTop, ∀ rev : Bool,
      let V := secondConditional F W L η (d n)
      let u := driftOrdered F (d n) μ rev
      let X := seqPrefix (m+1) ∘ ordinaryPhysicalStream F
      V.real {z | ¬ (u z ∈ smallDisk (d n) r ↔ X (orderedReplica F rev z) ∈ S)} < ε := by
  let ρ := ν.map (fun x => -x)
  have neg : Measurable (fun x : ℝ => -x) := measurable_id.neg
  let : IsProbabilityMeasure ρ := ⟨by unfold ρ; rw [Measure.map_apply neg MeasurableSet.univ]; simp⟩
  have y0 : (∫ x, x ∂ρ) = 0 := by
    unfold ρ
    rw [integral_map neg.aemeasurable (by fun_prop),integral_neg,m0,neg_zero]
  have y2 : (∫ x, x^2 ∂ρ) = 1 := by
    unfold ρ
    rw [integral_map neg.aemeasurable (by fun_prop)]
    simpa only [neg_sq] using m2
  let U := W.map (flipRaw F)
  let : IsProbabilityMeasure U := flipRaw_prob W
  have half : 0 < ε/2 := by positivity
  obtain ⟨b,bp,_,origin⟩ := shifted_actual_origin_decision F ρ (centered_memLp_two y2) y2 U
    (flipRaw_raw ν W raw) (flipRaw_indep W ind) (flipRaw_noise W noise) μ half
  let a := min r b
  have ap : 0 < a := lt_min rp bp
  have ar : a ≤ r := min_le_left ..
  let J := {x : ℝ | a ≤ |x| ∧ |x| ≤ r}
  have jc : IsCompact J := by
    have eq : J = Icc (-r) r ∩ {x | a ≤ |x|} := by
      ext x
      simp only [J,mem_ofPred_eq,mem_inter_iff,mem_Icc,abs_le]
      tauto
    rw [eq]
    exact isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have ann := shifted_actual_compact_decision F ρ (centered_memLp_two y2) y0 y2 U
    (flipRaw_raw ν W raw) (flipRaw_indep W ind) (flipRaw_noise W noise) μ J jc ap ar r1
    (fun _ hx => hx) half
  obtain ⟨m,hm⟩ := ((tendsto_add_atTop_nat 1).eventually ann).exists
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  refine ⟨m,driftCylinder μ m J,driftCylinder_meas μ m jc,?_⟩
  filter_upwards [grow.eventually_ge_atTop 2,grow.eventually_ge_atTop (m+1)] with n wh cut
  intro rev V u X
  let : IsFiniteMeasure V := second_finite F W L η (d n)
  let h := terminalCut (d n)
  let f := fun _ : Fin 2 => forwardBarrier h L η
  have cf (i) : Continuous (f i) := by unfold f forwardBarrier; fun_prop
  have fp (i) (t) (_ : t ∈ escapeWindow h) : 0 ≤ f i t := mul_nonneg lp (exp_pos _).le
  have near := origin a ap.le (min_le_right ..) (d n) wh _ (escapeWindow_nonempty h)
    isCompact_Icc (escapeWindow_band h) f cf fp rev
  have far := hm (d n) wh cut _ (escapeWindow_nonempty h)
    isCompact_Icc (escapeWindow_band h) f cf fp rev
  let A := {z | ¬ (u z ∈ smallDisk (d n) a ↔ u z 0 < 0)}
  let B := {z | ¬ (u z ∈ smallNegative (d n+1) J ↔ u z ∈ smallNegative (m+1) J)}
  have sub : {z | ¬ (u z ∈ smallDisk (d n) r ↔
      X (orderedReplica F rev z) ∈ driftCylinder μ m J)} ⊆ A ∪ B := by
    intro z hz
    by_cases h : u z ∈ smallDisk (d n) a ↔ u z 0 < 0
    · right
      intro b
      exact hz ((split_small_disk ar _ _).trans ((and_congr h b).trans
        (driftCylinder_read (n:=d n) (m:=m) cut μ J rev z).symm))
    exact Or.inl h
  let w := fun z i => μ + orderedDegree F (d n) rev z i
  let R := {z | ¬ ((∀ x : ℝ, |x| ≤ a → 0 < (kac (d n+1) (w z)).eval x) ↔ 0 < w z 0)}
  let T := {z | ¬ ((∀ x ∈ J, 0 < (kac (d n+1) (w z)).eval x) ↔
      ∀ x ∈ J, 0 < (kac (m+1) (w z)).eval x)}
  have pa : V.real A < ε/2 := by
    have eq : A = (fun z => flipRaw F ∘ z) ⁻¹' R := by
      ext z
      simp only [A,R,w,smallDisk,smallNegative,mem_ofPred_eq,mem_preimage,flipRaw_eval,
        neg_pos,u]
      rw [flipRaw_ordered,←sub_eq_add_neg,sub_pos]
      simp only [driftOrdered,sub_neg]
    rw [eq]
    exact (flipRaw_price W (d n) L η R).trans_lt near
  have pb : V.real B < ε/2 := by
    have eq : B = (fun z => flipRaw F ∘ z) ⁻¹' T := by
      ext z
      simp only [B,T,w,smallNegative,mem_ofPred_eq,mem_preimage,flipRaw_eval,neg_pos,u]
    rw [eq]
    exact (flipRaw_price W (d n) L η T).trans_lt far
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans_lt
    ((add_lt_add pa pb).trans_le (by linarith))

#print axioms second_single_disk
end KiwiLean.R033
