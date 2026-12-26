import KiwiLean.R033.PhysicalTerminalReplacement
import KiwiLean.R033.SignedTerminalFloor

/-! Under the zero reference wall there is a uniform positive price
for the actual strict polynomial event on any fixed compact large end.
The starting degree can depend on the compact interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem physical_terminal_floor (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 0 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    (η : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ᶠ n in atTop,
      c ≤ (terminalConditional F W 0 η (d n)).real (physicalTerminalTest F (d n) K) := by
  let h := terminalCut ∘ d
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have h2 (n) : 2 ≤ h n := by
    change 2 ≤ 2*(d n/4)
    have := d4 n
    omega
  obtain ⟨P,μ,p,weak,inv,_,push,conv⟩ := signed_terminal_convergence F W ind noise grow h2
    (le_refl 0) η
  have agree := terminalWall_eventually 0 0 η grow
  have null : NoSignedContact (μ.map (reverseSignedAt 0)) := p.signed_contact (reverseEndWall_cont ..)
    (fun t _ => reverseEndWall_nonneg (le_refl 0) t) agree weak inv
  have eq : reverseEndWall 0 0 η = fun _ => 0 := by ext; simp [reverseEndWall]
  rw [eq] at agree inv
  obtain ⟨c,cp,floor⟩ := p.terminal_floor agree weak inv
  refine ⟨c/2,by positivity,?_⟩
  intro K kp
  have limit := compactTerminal_limit null kp conv (tendsto_const_nhds (x:=(2:ℝ)))
    (tendsto_const_nhds (x:=(0:ℝ)))
  have diff := physical_terminal_replacement F ν H W raw ind noise good hg bp I
    big even d4 (le_refl 0) η kp
  filter_upwards [limit.eventually_const_le ((show 3*c/4 < c by linarith).trans_le (floor K)),
    diff.eventually_le_const (by positivity : 0 < c/4)] with n large small
  let Q := terminalConditional F W 0 η (d n)
  have : IsFiniteMeasure Q := by unfold Q terminalConditional; infer_instance
  let A := physicalTerminalTest F (d n) K
  let B := terminalProxy F (d n) K
  have low : 3*c/4 ≤ Q.real B := by
    exact large.trans_eq (congrArg ENNReal.toReal ((push n).measure_preimage
      (compactTerminalTest_meas K 2 0).nullMeasurableSet)).symm
  have sub : B ⊆ (A ∆ B) ∪ A := by
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inr h
    exact Or.inl (Or.inr ⟨hx,h⟩)
  have bd := (measureReal_mono (μ:=Q) sub (measure_ne_top Q _)).trans (measureReal_union_le ..)
  change Q.real (A ∆ B) ≤ c/4 at small
  change c/2 ≤ Q.real A
  linarith only [bd,small,low]

#print axioms physical_terminal_floor
end KiwiLean.R033
