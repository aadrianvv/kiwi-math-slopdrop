import KiwiLean.R033.SecondWallSquare
import KiwiLean.R033.InteriorShellPrice

/-! Tightening both negative-argument tests incurs at most the
conditional loss incurred by tightening all four tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem second_shell_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {p D ε : ℝ} (pp : 1 < p) (dn : 0 ≤ D) (ep : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ {h : ℕ}, 2 ≤ h →
      ∀ (f : ℝ → ℝ), Continuous f → (∀ t ∈ escapeWindow h, 0 ≤ f t) → ∀ s c : ℝ,
      let Q := ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W)) (secondWall F h f)
      Q.real (secondWall F h (f-interiorCut s c p D J))ᶜ ≤ ε := by
  filter_upwards [interior_shell_price F W ind noise pp dn ep] with J cheap
  intro h wh f cf fp s c Q
  let V := Measure.pi fun _ : Fin 3 => W
  let g := f-interiorCut s c p D J
  let A := secondWall F h f
  let B := secondWall F h g
  let U := physicalWall F h (escapeWindow h) f
  let T := physicalWall F h (escapeWindow h) g
  have cg : Continuous g := cf.sub (interiorCut_cont ..)
  have le (t : ℝ) : g t ≤ f t := sub_le_self _ (interiorCut_bounds
    (zero_le_one.trans pp.le) dn s c J t).1
  have ba : B ⊆ A := fun _ hz =>
    ⟨fun t ht => (hz.1 t ht).trans (le t),fun t ht => (hz.2 t ht).trans (le t)⟩
  have tu : T ⊆ U := fun _ hz i t ht => (hz i t ht).trans (le t)
  have ms (k) (ck : Continuous k) : MeasurableSet (secondWall F h k) := by
    have m := physical_second_sign_meas F h _ isCompact_Icc (escapeWindow_nonempty h) ck
    exact (m.preimage (measurable_pi_apply (0 : Fin 3))).inter
      (m.preimage (measurable_pi_apply (1 : Fin 3)))
  obtain ⟨_,law⟩ := physical_common_wall_law F W ind noise h
  have cost {X Y : Set (Fin 3 → DyadicWorld F)} (mx : MeasurableSet X)
      (my : MeasurableSet Y) (sub : Y ⊆ X) :
      (ProbabilityTheory.cond V X).real Yᶜ = (V.real X - V.real Y) / V.real X := by
    rw [←measureReal_sdiff sub my,Set.sdiff_eq,measureReal_def,cond_apply mx]
    simp only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]
  have low := cheap wh _ (escapeWindow_nonempty h) (escapeWindow_band h) _ cf fp s c
  change (ProbabilityTheory.cond V U).real Tᶜ ≤ ε at low
  rw [cost (law _ (escapeWindow_nonempty h) _ cf).1 (law _ (escapeWindow_nonempty h) _ cg).1 tu,
    ←second_wall_square F W ind noise h f cf,←second_wall_square F W ind noise h g cg] at low
  change (ProbabilityTheory.cond V A).real Bᶜ ≤ ε
  rw [cost (ms _ cf) (ms _ cg) ba]
  by_cases z : V.real A = 0
  · rw [z,div_zero]; exact ep.le
  have ap : 0 < V.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm z)
  have bp : 0 ≤ V.real B := measureReal_nonneg
  apply le_trans _ low
  change _ ≤ (V.real A^2 - V.real B^2) / V.real A^2
  rw [sub_div,sub_div,div_self z,div_self (pow_ne_zero _ z),←div_pow]
  exact sub_le_sub_left (pow_le_of_le_one (div_nonneg bp ap.le)
    ((div_le_one ap).mpr (measureReal_mono ba)) (by decide)) _

#print axioms second_shell_price
end KiwiLean.R033
