import KiwiLean.R007.OrdinaryFixedExitMark

/-! A true finite-cap replacement for the permanent Gibbs integer
comparison, with fixed marks and loads selected before the side and
temperature sequences. The entrance test may depend on the entire
main sheet, the sum sheet and all auxiliary uniforms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.Switch
open scoped ENNReal Topology ProbabilityTheory MeasureTheory

theorem ordinary_integer_exit_cap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a η θ : ℝ} (ap : 0 < a) (au : a < 1) (hp : 0 < η) (tp : 0 < θ) :
    ∃ p R : ℕ, 0 < p ∧ exp (-(R : ℝ)) ≤ a ∧
    ∀ L : ℝ, (R : ℝ) ≤ L →
    ∃ (v : Fin (p+1) → Driving) (D : Set (Ω × (Fin (p+1) → ℝ))),
      (∀ i, sheetSupported (Ioc 0 L) (v i)) ∧ MeasurableSet D ∧
    ∀ {m : ℕ → ℕ} {M : ℕ → ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) →
    ∀ᶠ n in atTop, ∀ (hm : 0 < m n) (mp : 0 < M n) (lim : (m n : ℝ) ≤ M n)
      {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ b : ℕ → ℝ, (∀ k ≤ m n, |b k| ≤ m n) →
      ∀ B : Set ((Ω × Ω) × (PacketIndex (m n) → unitInterval × unitInterval)), MeasurableSet B →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms (m n))
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      let E := {z : PermanentSample Ω (m n) | ((z.1.1.1,z.1.2),z.2) ∈ B}
      |Q.real (E ∩ (F ⁻¹' ordinaryLateComparison a (m n) b)) -
        Q.real (E ∩ {z | (z.1.1.2,fun i => J (whiteShift (T-L) (v i)) z.1.1.1) ∈ D})| ≤
          η * P.real A := by
  obtain ⟨p,R,pp,ra,S⟩ := ordinary_integer_exit_approximation law ap au hp
  refine ⟨p,R,pp,ra,?_⟩
  intro L width
  refine ⟨ordinaryExitProbe false a θ p R L,ordinaryExitMark J a θ p R L,
    ordinary_exit_probe_supported false a θ p R width,ordinary_exit_mark_meas J a θ p R L,?_⟩
  intro m M ml cap heat
  filter_upwards [S ml cap heat tp] with n approx
  intro hm mp lim ι _ t h T time times levels b bound B mb A Q F E
  have H := approx hm mp lim t h time times levels b bound E
  have eq := fixed_exit_mark_identity law (P.restrict A) (permanentUniforms (m n)) a θ p R (m n) L mb
  dsimp only at H eq
  rw [eq] at H
  exact H

#print axioms ordinary_integer_exit_cap
end KiwiLean.R007.Gaussian
