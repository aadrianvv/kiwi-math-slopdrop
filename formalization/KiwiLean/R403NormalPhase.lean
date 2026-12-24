import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

/-! R403 §4: build a common measurable phase for a countable family
of normal eigenfunctions. The first nonzero phase is well-defined
on their union of supports and satisfies the same covariance. -/

open Filter MeasureTheory Set
open scoped ComplexConjugate Classical

namespace KiwiLean.R403.NormalPhase

noncomputable def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem measurable_phase : Measurable phase := measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)

theorem phase_norm (z : ℂ) : ‖phase z‖ = if z = 0 then 0 else 1 := by
  by_cases h : z = 0
  · simp [phase,h]
  · simp [phase,Complex.norm_real,h,norm_ne_zero_iff.mpr h]

theorem phase_mul_unit {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    phase (c*z) = c*phase z := by
  simp only [phase,norm_mul,hc,one_mul,mul_div_assoc]

variable {X I : Type*}

def Eligible (f : ℕ → X → ℂ) (x : X) : ℕ → Prop
  | 0 => ∀ n : ℕ, f n x = 0
  | n+1 => f n x ≠ 0

theorem exists_eligible (f : ℕ → X → ℂ) (x : X) : ∃ n, Eligible f x n := by
  by_cases h : ∀ n, f n x = 0
  · exact ⟨0,h⟩
  · push Not at h
    obtain ⟨n,hn⟩ := h
    exact ⟨n+1,hn⟩

noncomputable def chooseIndex (f : ℕ → X → ℂ) (x : X) : ℕ :=
  Nat.find (exists_eligible f x)

noncomputable def chosenPhase (f : ℕ → X → ℂ) (x : X) : ℂ :=
  match chooseIndex f x with
  | 0 => 0
  | n+1 => phase (f n x)

theorem measurable_index [MeasurableSpace X] {f : ℕ → X → ℂ} (hf : ∀ n, Measurable (f n)) :
    Measurable (chooseIndex f) := by
  apply measurable_find
  intro n
  cases n with
  | zero =>
    change MeasurableSet {x | ∀ k, f k x = 0}
    rw [show {x | ∀ k, f k x = 0} = ⋂ k, {x | f k x = 0} by ext; simp]
    exact MeasurableSet.iInter (fun k => measurableSet_eq_fun (hf k) measurable_const)
  | succ n =>
    exact (measurableSet_eq_fun (hf n) measurable_const).compl

theorem measurable_chosenPhase [MeasurableSpace X] {f : ℕ → X → ℂ} (hf : ∀ n, Measurable (f n)) :
    Measurable (chosenPhase f) := by
  let eval (p : X × ℕ) := match p.2 with | 0 => (0 : ℂ) | n+1 => phase (f n p.1)
  have he : Measurable eval := by
    apply measurable_from_prod_countable_left
    intro n
    cases n with
    | zero => exact measurable_const
    | succ n => exact measurable_phase.comp (hf n)
  exact he.comp (measurable_id.prodMk (measurable_index hf))

theorem chosenPhase_norm (f : ℕ → X → ℂ) (x : X) :
    ‖chosenPhase f x‖ = if ∀ n, f n x = 0 then 0 else 1 := by
  have h := Nat.find_spec (exists_eligible f x)
  change Eligible f x (chooseIndex f x) at h
  by_cases hall : ∀ n, f n x = 0
  · have ez : chooseIndex f x = 0 := (Nat.find_eq_zero _).mpr hall
    simp [chosenPhase,ez,hall]
  · cases e : chooseIndex f x with
    | zero => rw [e] at h; exact False.elim (hall h)
    | succ n =>
      rw [e] at h
      have hn : f n x ≠ 0 := h
      simp [chosenPhase,e,phase_norm,hn,hall]

theorem chosenPhase_ae_covariance [MeasurableSpace X] (μ : Measure X) (τ : I → X → X) (χ : I → ℂ)
    (hu : ∀ i, ‖χ i‖ = 1) (f : ℕ → X → ℂ)
    (eig : ∀ i n, ∀ᵐ x ∂μ, f n (τ i x) = χ i * f n x) :
    ∀ i, ∀ᵐ x ∂μ, chosenPhase f (τ i x) = χ i * chosenPhase f x := by
  intro i
  filter_upwards [ae_all_iff.2 (eig i)] with x he
  have chi : χ i ≠ 0 := by
    intro h
    have hz := hu i
    rw [h,norm_zero] at hz
    exact zero_ne_one hz
  have z (n : ℕ) : f n (τ i x) = 0 ↔ f n x = 0 := by
    rw [he n,mul_eq_zero]
    simp [chi]
  have ix : chooseIndex f (τ i x) = chooseIndex f x := by
    unfold chooseIndex
    apply Nat.find_congr'
    intro n
    cases n with
    | zero => exact forall_congr' z
    | succ n => exact not_congr (z n)
  unfold chosenPhase
  rw [ix]
  cases chooseIndex f x with
  | zero => simp
  | succ n => change phase (f n (τ i x)) = χ i * phase (f n x); rw [he n, phase_mul_unit (hu i)]

#print axioms chosenPhase_ae_covariance

end KiwiLean.R403.NormalPhase
