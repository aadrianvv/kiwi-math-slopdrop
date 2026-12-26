import KiwiLean.R033.SmallCylinder
import KiwiLean.R033.FourOriginDecision

/-! Replace the compact strict decision on each whole ordering
by one fixed Borel test of a finite prefix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

def smallDisk (n : ℕ) (r : ℝ) := smallNegative (n+1) {x | |x| ≤ r}

theorem split_small_disk {r a : ℝ} (ar : a ≤ r) (u : ℕ → ℝ) (n : ℕ) :
    u ∈ smallDisk n r ↔ u ∈ smallDisk n a ∧
      u ∈ smallNegative (n+1) {x | a ≤ |x| ∧ |x| ≤ r} := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (le_trans hx ar),fun x hx => h x hx.2⟩
  rintro ⟨ha,hb⟩ x hx
  rcases le_total |x| a with e|e
  · exact ha x e
  exact hb x ⟨e,hx⟩

theorem four_single_disk (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    {r ε : ℝ} (rp : 0 < r) (r1 : r < 1) (ep : 0 < ε) :
    ∃ (m : ℕ) (S : Set (Fin (m+1) → ℝ)), MeasurableSet S ∧
    ∀ᶠ n in atTop, ∀ rev : Bool,
      let V := terminalConditional F W L η (d n)
      let u := orderedDegree F (d n) rev
      let X := seqPrefix (m+1) ∘ ordinaryPhysicalStream F
      V.real {z | ¬ (u z ∈ smallDisk (d n) r ↔ X (orderedReplica F rev z) ∈ S)} < ε := by
  have half : 0 < ε/2 := by positivity
  obtain ⟨a,ap,ar,origin⟩ := four_origin_decision F ν H m2 W raw ind noise big lp η rp half
  let J := {x : ℝ | a ≤ |x| ∧ |x| ≤ r}
  have jc : IsCompact J := by
    have eq : J = Icc (-r) r ∩ {x | a ≤ |x|} := by
      ext x
      simp only [J,mem_ofPred_eq,mem_inter_iff,mem_Icc,abs_le]
      tauto
    rw [eq]
    exact isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have ann := four_annulus_decision F ν H m0 m2 W raw ind noise big lp η J jc ap ar r1
    (fun _ hx => hx) half
  obtain ⟨m,hm⟩ := ((tendsto_add_atTop_nat 1).eventually ann).exists
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  refine ⟨m,smallCylinder m J,(smallCylinder_open _ jc).measurableSet,?_⟩
  filter_upwards [origin,hm,grow.eventually_ge_atTop (m+1)] with n near far cut
  intro rev V u X
  let : IsFiniteMeasure V := terminal_finite F W L η (d n)
  let A := {z | ¬ (u z ∈ smallDisk (d n) a ↔ u z 0 < 0)}
  let B := {z | ¬ (u z ∈ smallNegative (d n+1) J ↔ u z ∈ smallNegative (m+1) J)}
  have sub : {z | ¬ (u z ∈ smallDisk (d n) r ↔
      X (orderedReplica F rev z) ∈ smallCylinder m J)} ⊆ A ∪ B := by
    intro z hz
    by_cases h : u z ∈ smallDisk (d n) a ↔ u z 0 < 0
    · right
      intro b
      exact hz ((split_small_disk ar _ _).trans ((and_congr h b).trans
        (cylinder_read (n:=d n) (m:=m) cut J rev z).symm))
    exact Or.inl h
  have pa : V.real A < ε/2 := near rev
  have pb : V.real B < ε/2 := far rev
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans_lt
    ((add_lt_add pa pb).trans_le (by linarith))

#print axioms four_single_disk
end KiwiLean.R033
