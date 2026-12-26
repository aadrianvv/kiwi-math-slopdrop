import KiwiLean.R033.InitialStreamCluster

/-! Marginal probabilities of initial tests in either ordering
under all four barriers. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem conditional_replica_mass (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ} (hd : 2 ≤ terminalCut d) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    (rev : Bool) {E : Set (DyadicWorld F)} (me : MeasurableSet E) :
    let A := symmetricPhysicalEvent F (terminalCut d) L η
    let V := terminalConditional F W L η d
    V.real ((fun z => if rev then z 1 else z 0) ⁻¹' E) = W.real (A ∩ E) / W.real A := by
  intro A V
  obtain ⟨Q,hQ,hp⟩ := conditional_worlds F W ind noise hd lp η
  rw [terminalWall_event] at hQ
  have reduced : V.real ((fun z => if rev then z 1 else z 0) ⁻¹' E) =
      (Q : Measure _).real E := by
    unfold Measure.real
    cases rev
    · have eq : ((fun z : Fin 3 → DyadicWorld F => z 0) ⁻¹' E) =
          firstWorlds F ⁻¹' (E ×ˢ univ) := by ext; simp [firstWorlds]
      simp only [Bool.false_eq_true,ite_false]
      rw [eq]
      unfold V terminalConditional
      rw [hp.measure_preimage (me.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod,measure_univ,mul_one]
    · have eq : ((fun z : Fin 3 → DyadicWorld F => z 1) ⁻¹' E) =
          firstWorlds F ⁻¹' (univ ×ˢ E) := by ext; simp [firstWorlds]
      simp only [ite_true]
      rw [eq]
      unfold V terminalConditional
      rw [hp.measure_preimage (MeasurableSet.univ.prod me).nullMeasurableSet,
        Measure.prod_prod,measure_univ,one_mul]
  rw [reduced,hQ]
  simp only [Measure.real,cond_apply' me,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm ..

theorem terminal_prefix_squares (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :

    ∃ k : ℕ, ∀ m : ℕ, 0 < m → ∀ E : Set (Fin m → ℝ), MeasurableSet E →
      ∀ᶠ n in atTop, ∀ rev : Bool,
        let g := seqPrefix m ∘ ordinaryPhysicalStream F
        let V := terminalConditional F W L η (d n)
        let Z := fun z : Fin 3 → DyadicWorld F => if rev then z 1 else z 0
        (V.real (Z ⁻¹' (g ⁻¹' E)))^2 ≤ 3^k * (m:ℝ)^k * W.real (g ⁻¹' E) := by
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  obtain ⟨k,price⟩ := symmetric_prefix_squares F W ind noise grow lp η
  refine ⟨k,?_⟩
  intro m mp E me
  filter_upwards [price m mp E me,grow.eventually_ge_atTop 2] with n hn h2
  intro rev g V Z
  rw [conditional_replica_mass F W ind noise (d:=d n) h2 lp η rev
    (initial_prefix_mark F me).1]
  exact hn

#print axioms terminal_prefix_squares
end KiwiLean.R033
