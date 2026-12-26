import KiwiLean.R033.InitialPrefixMark
import KiwiLean.R033.RawWindowPrefixPrice
import KiwiLean.R033.PricedStreamCompact
import KiwiLean.R033.SetwisePrefix

/-! Compactness at the small end and setwise convergence of every
finite prefix along a weakly convergent subsequence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem symmetricPhysicalEvent_pos (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ} (h2 : 2 ≤ h) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    W (symmetricPhysicalEvent F h L η) ≠ 0 := by
  let f := terminalWall 0 L η h
  let A := terminalTest (terminalStart h 0) 0 f
  let Q := clipBrownWindow F (exp_pos _) (exp_le_exp.mpr (reverseWindow_lt (terminalStart_wide h2 0)).le)
  have pair := physical_terminal_law F W ind noise h 0 Q
  have ma : MeasurableSet A := terminalTest_meas ..
  have nz : Q.rowMeasure A ≠ 0 := by
    have pos : 0 < Q.rowMeasure.real A := terminalTest_mass (terminalStart_wide h2 0) Q
      (fun t _ => mul_nonneg lp (exp_pos _).le)
    intro e
    rw [measureReal_def,e,ENNReal.toReal_zero] at pos
    exact pos.false
  have hpos : W (terminalEvent F h 0 f) ≠ 0 := by
    rw [terminalEvent_pair,pair.measure_preimage (ma.prod ma).nullMeasurableSet,Measure.prod_prod]
    exact mul_ne_zero nz nz
  rw [← terminalWall_event F h 0 L η]
  exact hpos

theorem symmetric_prefix_squares (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ → ℕ} (big : Tendsto h atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    ∃ k : ℕ, ∀ m : ℕ, 0 < m → ∀ E : Set (Fin m → ℝ), MeasurableSet E →
      ∀ᶠ n in atTop,
        let A := symmetricPhysicalEvent F (h n) L η
        let g := fun z => seqPrefix m (ordinaryPhysicalStream F z)
        (W.real (A ∩ g ⁻¹' E) / W.real A)^2 ≤ 3^k * (m:ℝ)^k * W.real (g ⁻¹' E) := by
  obtain ⟨k,price⟩ := coupled_original_prefix_price F
  refine ⟨k,?_⟩
  intro m mp E me
  filter_upwards [big.eventually_ge_atTop 2,big.eventually_ge_atTop m] with n hn hm
  let R := (h n : ℝ)+2
  let S := Icc (log 2) (log R)
  let f := fun t => L * exp (-η * min (t-log 2) (log R-t))
  have rp : 0 < R := by unfold R; positivity
  have two : (0:ℝ) < 2 := by norm_num
  have ne : S.Nonempty := nonempty_Icc.mpr (log_le_log two (by unfold R; simp))
  have band (x) (hx : x ∈ S) : 2 ≤ exp x ∧ exp x ≤ R := by
    exact ⟨(log_le_iff_le_exp two).mp hx.1,(le_log_iff_exp_le rp).mp hx.2⟩
  have cf : Continuous f := by unfold f; fun_prop
  have fp (x) (_ : x ∈ S) : 0 ≤ f x := mul_nonneg lp (exp_pos _).le
  exact price W ind noise (h n) hn m mp hm S ne band f f cf cf fp fp E me


theorem symmetric_stream_cluster (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ → ℕ} (big : Tendsto h atTop atTop) (h2 : ∀ n, 2 ≤ h n) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    let A n := symmetricPhysicalEvent F (h n) L η
    let X := ordinaryPhysicalStream F
    ∃ (μ : ProbabilityMeasure (ℕ → ℝ)) (j : ℕ → ℕ), StrictMono j ∧
      ∀ m : ℕ, 0 < m → ∀ E : Set (Fin m → ℝ), MeasurableSet E →
        Tendsto (fun n => W.real (A (j n) ∩ (seqPrefix m ∘ X) ⁻¹' E) / W.real (A (j n)))
          atTop (𝓝 ((μ : Measure (ℕ → ℝ)).real (seqPrefix m ⁻¹' E))) := by
  intro A X
  have pos (n) : W (A n) ≠ 0 := symmetricPhysicalEvent_pos F W ind noise (h2 n) lp η
  obtain ⟨k,price⟩ := symmetric_prefix_squares F W ind noise big lp η
  let C (m : ℕ) := (3:ℝ)^k * (m:ℝ)^k
  let P n := conditionalStreamLaw W X (A n) (pos n)
  have hc := priced_stream_compact W ν X raw A pos C (fun _ => by unfold C; positivity) price
  obtain ⟨μ,_,j,mono,weak⟩ := hc.isSeqCompact
    (fun n => subset_closure (Set.mem_range_self (f:=P) n))
  refine ⟨μ,j,mono,?_⟩
  intro m mp E me
  have cp : 0 < C m := by unfold C; positivity
  exact setwise_physical_prefix W ν X raw (A ∘ j) (fun n => pos (j n)) μ weak m cp
    (fun U mu => mono.tendsto_atTop.eventually (price m mp U mu)) E me

#print axioms symmetric_stream_cluster
end KiwiLean.R033
