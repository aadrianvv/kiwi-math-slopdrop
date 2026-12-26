import KiwiLean.R033.PhysicalTerminalBudget

/-! Under the actual four-wall conditioning, the compact strict
polynomial event can be replaced by a single fixed continuity test
on the signed terminal transforms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

def terminalProxy (F : FBM.{0} (1/2)) (n : ℕ) (K : ℝ) :=
  signedTerminalFour F (terminalCut n) ⁻¹' compactTerminalTest K 2 0

theorem physical_terminal_replacement (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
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
    Tendsto (fun n => (terminalConditional F W L η (d n)).real
      (physicalTerminalTest F (d n) K ∆ terminalProxy F (d n) K)) atTop (𝓝 0) := by
  let h := terminalCut ∘ d
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have h2 (n) : 2 ≤ h n := by
    change 2 ≤ 2*(d n/4)
    have := d4 n
    omega
  obtain ⟨P,μ,p,weak,inv,_,push,conv⟩ := signed_terminal_convergence F W ind noise grow h2 lp η
  have null : NoSignedContact (μ.map (reverseSignedAt 0)) := p.signed_contact (reverseEndWall_cont ..) (fun t _ => reverseEndWall_nonneg lp t)
    (terminalWall_eventually _ _ _ grow) weak inv
  have tail := physical_terminal_budget F ν H W raw ind noise good hg bp I big even d4 lp η kp
  refine compactTerminal_approximation null kp conv push (terminalRatio_limit.comp big) tail
    (T:=fun n => physicalTerminalTest F (d n) K) ?_
  intro n
  let V := Measure.pi (fun _ : Fin 3 => W)
  have full : ∀ᵐ z ∂V, ∀ i : Fin 3, ∀ j, fullPrimitiveMatch F (2^j) (z i j) :=
    ae_all_iff.mpr (fun i => (measurePreserving_eval (fun _ : Fin 3 => W) i).quasiMeasurePreserving.ae good)
  filter_upwards [full.filter_mono cond_absolutelyContinuous.ae_le] with z hz
  intro b
  exact terminal_cut_bound F (d n) z (fun _ h₁ h₂ rev sg =>
    whole_right_sample_error F (even n) z hz h₁ h₂ rev sg)

theorem marked_terminal_transfer {X : Type} [MeasurableSpace X] {W : ℕ → Measure X}
    [∀ n, IsFiniteMeasure (W n)] {A B : ℕ → Set X}
    (small : Tendsto (fun n => (W n).real (A n ∆ B n)) atTop (𝓝 0)) (E : ℕ → Set X) :
    Tendsto (fun n => (W n).real (A n ∩ E n) - (W n).real (B n ∩ E n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ small
  intro n
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  have right : A n ∩ E n ⊆ (A n ∆ B n) ∪ (B n ∩ E n) := by
    intro x hx
    by_cases h : x ∈ B n
    · exact Or.inr ⟨h,hx.2⟩
    exact Or.inl (Or.inl ⟨hx.1,h⟩)
  have left : B n ∩ E n ⊆ (A n ∆ B n) ∪ (A n ∩ E n) := by
    intro x hx
    by_cases h : x ∈ A n
    · exact Or.inr ⟨h,hx.2⟩
    exact Or.inl (Or.inr ⟨hx.1,h⟩)
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono right).trans (measureReal_union_le ..)),
    sub_le_iff_le_add.mpr ((measureReal_mono left).trans (measureReal_union_le ..))⟩

#print axioms physical_terminal_replacement
#print axioms marked_terminal_transfer
end KiwiLean.R033
