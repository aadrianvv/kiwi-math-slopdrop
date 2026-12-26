import KiwiLean.R033.SecondMarkLimits

/-! Remove the unused sign constraint by monotone approximation at both ends. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem second_terminal_budget (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 0 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {L : ℝ} (lp : 0 ≤ L) (η : ℝ) {K : ℝ} (kp : 0 ≤ K) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto
      (fun n => (secondConditional F W L η (d n)).real
        {z | b n ≤ wholeRightError F (d n) K z}) atTop (𝓝 0) := by
  obtain ⟨C,_,clock,int,bound,price⟩ := coupled_whole_right F ν H W raw ind noise good hg bp I
  let V := Measure.pi (fun _ : Fin 3 => W)
  let A := fun n => symmetricSecondEvent F (terminalCut (d n)) L η
  let E := fun n => wholeRightError F (d n) K
  have pos (n) : 0 ≤ᵐ[V] E n := by
    filter_upwards [bound] with z hz
    exact (abs_nonneg _).trans (hz (d n) (even n) K 0 le_rfl kp false false)
  apply conditional_error_threshold (V:=V) (A:=A) (E:=E) (fun _ => symmetricSecond_meas ..)
    (fun _ => int ..) pos
  have floor (n) : 0 ≤ (∫ z in A n, E n z ∂V)/V.real (A n) :=
    div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae (pos n))) measureReal_nonneg
  have middle : Tendsto (fun n => 3*(∫ x, |x| ∂ν)/sqrt (terminalScale (d n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (terminalScale_tendsto.comp big))
  have top := ((clock.comp big).const_mul (2*(1+K))).add middle
  rw [mul_zero,zero_add] at top
  refine squeeze_zero floor ?_ top
  intro n
  let R := terminalScale (d n)
  let S := Icc (log 2) (log R)
  let f := fun t => L * exp (-η * min (t-log 2) (log R-t))
  have rp : 0 < R := by unfold R terminalScale; positivity
  have ne : S.Nonempty := nonempty_Icc.mpr
    (log_le_log (by norm_num) (by unfold R terminalScale; simp))
  have band (x : ℝ) (hx : x ∈ S) : 2 ≤ exp x ∧ exp x ≤ R :=
    ⟨(log_le_iff_le_exp (by norm_num)).mp hx.1,(le_log_iff_exp_le rp).mp hx.2⟩
  have cf : Continuous f := by unfold f; fun_prop
  have fp (x : ℝ) (_ : x ∈ S) : 0 ≤ f x := mul_nonneg lp (exp_pos _).le
  let D := fun j : ℕ => physicalSignedEvent F (terminalCut (d n)) S (fun _ => j) f
  let T := fun j => endsEvent (D j) (D j)
  have mono : Monotone D := by
    intro i j ij z hz
    exact ⟨fun t ht => (hz.1 t ht).trans (by change (i:ℝ) ≤ j; exact_mod_cast ij),hz.2⟩
  have mt (j) : MeasurableSet (T j) := by
    have m : MeasurableSet (D j) := physical_signed_meas F _ S ne continuous_const cf
    exact (m.preimage (measurable_pi_apply (0 : Fin 3))).inter
      (m.preimage (measurable_pi_apply (1 : Fin 3)))
  have inc : Monotone T := fun _ _ e _ hz => ⟨mono e hz.1,mono e hz.2⟩
  have eq : A n = ⋃ j, T j := by
    change endsEvent (physicalSecondSign F (terminalCut (d n)) S f)
      (physicalSecondSign F (terminalCut (d n)) S f) = _
    rw [physical_second_union _ _ _ isCompact_Icc]
    ext z
    constructor
    · rintro ⟨l,r⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp l
      obtain ⟨j,hj⟩ := mem_iUnion.mp r
      exact mem_iUnion.mpr ⟨max i j,mono (le_max_left ..) hi,mono (le_max_right ..) hj⟩
    intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨mem_iUnion.mpr ⟨i,hi.1⟩,mem_iUnion.mpr ⟨i,hi.2⟩⟩
  have wh : 2 ≤ terminalCut (d n) := by have := d4 n; unfold terminalCut; omega
  have nz : V.real (A n) ≠ 0 := by
    have h := secondPhysical_pos W ind noise wh lp η
    have m := secondPhysicalEvent_meas F (terminalCut (d n)) L η
    have q := (first_two_of_three W).measure_preimage (m.prod m).nullMeasurableSet
    rw [Measure.prod_prod] at q
    exact ENNReal.toReal_ne_zero.mpr ⟨q.symm ▸ mul_ne_zero h h,measure_ne_top _ _⟩
  rw [eq] at nz ⊢
  have ti := tendsto_setIntegral_of_monotone mt inc ((int (d n) K).integrableOn (s:=⋃ j,T j))
  have tm : Tendsto (fun j => V.real (T j)) atTop (𝓝 (V.real (⋃ j,T j))) :=
    (ENNReal.tendsto_toReal (measure_ne_top V _)).comp (tendsto_measure_iUnion_atTop (μ:=V) inc)
  refine le_of_tendsto (ti.div tm nz) (Eventually.of_forall fun j => ?_)
  exact price _ (even n) (d4 n) K kp S S ne ne band band (fun _ => j) f (fun _ => j) f
    continuous_const cf continuous_const cf (fun _ _ => Nat.cast_nonneg _) fp
    (fun _ _ => Nat.cast_nonneg _) fp

#print axioms second_terminal_budget
end KiwiLean.R033
