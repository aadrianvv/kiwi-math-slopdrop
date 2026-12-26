import KiwiLean.R033.TwinReplacement
import KiwiLean.R033.SignedTerminalFloor

/-! A uniform positive lower bound for the actual strict terminal tests on the negative axis, under the two surviving second-sign constraints. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem second_terminal_floor (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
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
      c ≤ (secondConditional F W 0 η (d n)).real
        {z | ∀ rev : Bool, ∀ w ∈ Icc 0 K,
          (kac (d n + 1) (orderedDegree F (d n) rev z)).eval
            (-exp (-(w / terminalScale (d n)))) < 0} := by
  let h := terminalCut ∘ d
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have h2 (n) : 2 ≤ h n := by
    change 2 ≤ 2*(d n/4)
    have := d4 n
    omega
  let G := secondBrown F
  let U := secondLaw F W
  let : IsProbabilityMeasure U := secondLaw_prob W
  have ii := secondLaw_indep W ind
  have nn := secondLaw_noise W noise
  obtain ⟨P,μ,p,weak,inv,_,push,conv⟩ := signed_terminal_convergence G U ii nn grow h2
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
  have diff := twin_replacement F ν H W raw ind noise good hg bp I
    big even d4 0 (le_refl 0) η kp
  filter_upwards [limit.eventually_const_le ((show 3*c/4 < c by linarith).trans_le (floor K)),
    diff.eventually_le_const (by positivity : 0 < c/4)] with n large small
  let R := secondConditional F W 0 η (d n)
  let : IsProbabilityMeasure R := secondConditional_prob W ind noise (h2 n) (le_refl 0) η
  let Q := R.prod R
  let A := twinTest F (d n) 0 K
  let B := twinProxy F (d n) K
  have pres := (push n).comp (twinLift_cond W 0 η (d n))
  have low : 3*c/4 ≤ Q.real B := by
    exact large.trans_eq (congrArg ENNReal.toReal (pres.measure_preimage
      (compactTerminalTest_meas K 2 0).nullMeasurableSet)).symm
  have sub : B ⊆ (A ∆ B) ∪ A := by
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inr h
    exact Or.inl (Or.inr ⟨hx,h⟩)
  have bd := (measureReal_mono (μ:=Q) sub (measure_ne_top Q _)).trans (measureReal_union_le ..)
  change Q.real (A ∆ B) ≤ c/4 at small
  have base : c/2 ≤ Q.real A := by linarith only [bd,small,low]
  have sub' : A ⊆ secondRightTest F (d n) 0 K ×ˢ univ := fun _ hz => ⟨hz.1,mem_univ _⟩
  have res := base.trans (measureReal_mono sub')
  unfold Q at res
  rw [measureReal_prod_prod,probReal_univ,mul_one,secondRight_zero] at res
  exact res

#print axioms second_terminal_floor
end KiwiLean.R033
