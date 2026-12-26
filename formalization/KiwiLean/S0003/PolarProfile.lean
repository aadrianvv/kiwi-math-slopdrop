import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Dirichlet capacity in polar variables for a radial graph.

For d ≥ 3 write β = d − 2, t = r^(-β), J(θ) = R(θ)^β and
s = t J(θ). The exterior of the graph r = R(θ) has 0 < s < 1.
The normalized angular measure is ν. A profile v(θ,t) equals one
inside the obstacle and is zero at infinity. Its radial trace as
a function of s is the primitive of w. At fixed physical radius,
βs q bounds its local angular slope. These conditions encode
absolute continuity along rays and Lipschitz angular slices.
The radial and angular terms of the Dirichlet integral, divided
by the capacity of the unit ball, have sum

  ∫ J(θ) ∫₀¹ (w(θ,s)² + q(θ,s)²) ds dν(θ).

We take this polar variational definition throughout. Equivalence
with a Green-kernel or killed-form definition is a separate issue. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Polar

def unit : Set ℝ := Icc 0 1

lemma unit_volume : volume.real unit = 1 := by
  simp [unit,Real.volume_real_Icc]

instance finite_unit : IsFiniteMeasure (volume.restrict unit) := by
  unfold unit
  infer_instance

variable {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]

def rayEnergy (w q : Θ → ℝ → ℝ) (θ : Θ) :=
  ∫ s in unit, (w θ s)^2 + (q θ s)^2

structure Profile (ν : Measure Θ) (β : ℝ) (J : Θ → ℝ) where
  v : Θ → ℝ → ℝ
  w : Θ → ℝ → ℝ
  q : Θ → ℝ → ℝ
  continuous : Continuous v.uncurry
  interior : ∀ θ t, 1 ≤ t * J θ → v θ t = 1
  primitive : ∀ θ s, s ∈ unit → v θ (s / J θ) = ∫ u in Icc (0:ℝ) s, w θ u
  radial : ∀ θ, IntegrableOn (w θ) unit
  slice : ∀ t : ℝ, 0 ≤ t → ∃ L : ℝ, ∀ θ φ, |v θ t-v φ t| ≤ L * dist θ φ
  slope : ∀ θ, ∀ s ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ φ in 𝓝 θ,
    |v θ (s/J θ)-v φ (s/J θ)| ≤ β*s*(q θ s + ε)*dist θ φ
  square : ∀ θ, IntegrableOn (fun s => (w θ s)^2 + (q θ s)^2) unit
  finite : Integrable (fun θ => J θ * rayEnergy w q θ) ν

variable {ν : Measure Θ} {β : ℝ} {J : Θ → ℝ}

def Profile.energy (P : Profile ν β J) := ∫ θ, J θ * rayEnergy P.w P.q θ ∂ν

def capacity (ν : Measure Θ) (β : ℝ) (J : Θ → ℝ) :=
  sInf (range (Profile.energy (ν := ν) (β := β) (J := J)))

lemma Profile.ray_lower (P : Profile ν β J) (θ : Θ) (p : 0 < J θ) :
    1 ≤ rayEnergy P.w P.q θ := by
  have E : (∫ s in unit, P.w θ s) = 1 := by
    have H := P.primitive θ 1 (by simp [unit])
    rw [P.interior _ _ (by rw [div_mul_cancel₀ _ p.ne'])] at H
    exact H.symm
  have K : Integrable (fun s => 2 * P.w θ s) (volume.restrict unit) :=
    (P.radial θ).const_mul _
  have B : Integrable (fun s => 2 * P.w θ s - 1) (volume.restrict unit) :=
    K.sub (integrable_const _)
  have L := integral_mono B (P.square θ) (fun s => by
    dsimp only
    nlinarith [sq_nonneg (P.w θ s - 1),sq_nonneg (P.q θ s)])
  rw [integral_sub K (integrable_const _),integral_const_mul,E,setIntegral_const,unit_volume,
    one_smul,show (2:ℝ)*1-1=1 by norm_num] at L
  exact L

theorem Profile.energy_lower (P : Profile ν β J) (p : ∀ θ, 0 < J θ)
    (m : Integrable J ν) : (∫ θ, J θ ∂ν) ≤ P.energy := by
  refine integral_mono m P.finite (fun θ => ?_)
  exact le_mul_of_one_le_right (p θ).le (P.ray_lower θ (p θ))

end Polar
end KiwiLean.S0003
