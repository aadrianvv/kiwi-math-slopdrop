import KiwiLean.R033.EscapeTail

/-! No loss of mass outside the softened four-window event.
The small error is relative to unsoftened survival itself. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem physical_escape_bound (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {η ε : ℝ} (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      let V := Measure.pi fun _ : Fin 3 => W
      V.real ((physicalTerminalWord F n ⁻¹' negativeDegree n) \
        symmetricFourEvent F (terminalCut n) L η) ≤
        ε * V.real (symmetricFourEvent F (terminalCut n) 0 η) := by
  obtain ⟨p,D,pp,dn,power⟩ :=
    physical_escape_power F ν H m2 W raw ind noise good hg bp I (half_pos ep)
  filter_upwards [escape_excess_price F W ind noise pp dn hp (half_pos ep)] with L excess
  filter_upwards [evenQuarter_tendsto.eventually_ge_atTop 2] with n wh
  intro even V
  let h := terminalCut n
  let A := physicalTerminalWord F n ⁻¹' negativeDegree n
  let E := escapeEvent F h p D
  let S := symmetricFourEvent F h L η
  have sub : A \ S ⊆ (A \ E) ∪ (E \ S) := by
    rintro z ⟨a,s⟩
    by_cases g : z ∈ E
    · exact Or.inr ⟨g,s⟩
    exact Or.inl ⟨a,g⟩
  refine (measureReal_mono (μ:=V) sub).trans ((measureReal_union_le ..).trans ?_)
  exact (add_le_add (power wh even η) (excess (h:=terminalCut n) wh)).trans_eq (by rw [←add_mul,add_halves])

#print axioms physical_escape_bound
end KiwiLean.R033
