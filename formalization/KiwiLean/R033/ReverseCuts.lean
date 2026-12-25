import KiwiLean.R033.ReverseContinuumBox
import KiwiLean.R033.CommonPrefixBox

/-! Transport the reversed Gaussian overlap to prefix resampling. The
readout need only describe a section on a common full-measure set of
prefixes, and only for the good tails at the cut under consideration. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal MeasureTheory

variable {X : Type} [MeasurableSpace X]

structure ReverseCut {m : ℕ} (γ : Measure (Fin m → X))
    (A : Set ((Fin m → X) × (ℕ → X))) (G : Set (ℕ → X)) (J D : ℝ) where
  a : ℝ
  b : ℝ
  pos : 0 < a
  wide : 2*a ≤ b
  law : PathLaw (windowKernel a b)
  read : (Fin m → X) → law.Ω
  push : MeasurePreserving read γ law.μ
  wall : ℝ → ℝ
  cont : Continuous wall
  nonneg : ∀ t ∈ Icc (log a) (log b), 0 ≤ wall t
  tail : (ℕ → X) → ℝ → ℝ
  good : ∀ y ∈ G, goodReverseSuffix (log a) (log b) J D (1/2) wall (tail y)
  H : Set (Fin m → X)
  meas : MeasurableSet H
  full : ∀ᵐ w ∂γ, w ∈ H
  section_iff : ∀ w ∈ H, ∀ y ∈ G, (w,y) ∈ A ↔ read w ∈ reverseSection law wall (tail y)

def ReverseCuts (P Q : Measure (ℕ → X))
    (γ : ∀ n : ℕ, Measure (Fin n → X))
    (A : ∀ n : ℕ, Set ((Fin n → X) × (ℕ → X))) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ J D : ℝ, 0 ≤ J ∧ 0 ≤ D ∧ ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧
    ∃ G : Set (ℕ → X), MeasurableSet G ∧
    P.real (suffixAt m ⁻¹' Gᶜ) ≤ δ ∧ Q.real (suffixAt m ⁻¹' Gᶜ) ≤ δ ∧
    Nonempty (ReverseCut (γ m) (A m) G J D)

theorem ReverseCuts.box (F : FBM.{0} (1/2)) {P Q : Measure (ℕ → X)}
    {γ : ∀ n : ℕ, Measure (Fin n → X)} [∀ n, IsProbabilityMeasure (γ n)]
    {A : ∀ n : ℕ, Set ((Fin n → X) × (ℕ → X))}
    (h : ReverseCuts P Q γ A) : CommonPrefixBox P Q γ A := by
  intro δ d
  obtain ⟨J,D,jp,dp,cuts⟩ := h δ d
  obtain ⟨r,rp,price⟩ := reverse_continuum_box F jp dp
  refine ⟨r,rp,fun n => ?_⟩
  obtain ⟨m,le,G,mg,p,q,⟨C⟩⟩ := cuts n
  obtain ⟨E,W,me,mw,wp,low,sub⟩ := price C.pos C.wide C.law C.wall C.cont C.nonneg
  have restrict (B : Set (Fin m → X)) : (γ m).real (C.H ∩ B) = (γ m).real B := by
    apply measureReal_congr
    filter_upwards [C.full] with w hw
    exact propext (and_iff_right hw)
  refine ⟨m,le,G,mg,p,q,C.law.μ.real W,wp,C.H ∩ C.read ⁻¹' E,
    C.meas.inter (C.push.measurable me),?_,?_,?_⟩
  · rw [restrict]
    exact low.trans_eq (congrArg ENNReal.toReal (C.push.measure_preimage me.nullMeasurableSet)).symm
  · rintro ⟨w,y⟩ ⟨⟨hw,hE⟩,hy⟩
    exact (C.section_iff w hw y hy).mpr ((sub _ (C.good y hy)).1 hE)
  · intro y hy
    rw [← restrict]
    apply le_trans _ (le_of_eq (show (γ m).real (C.read ⁻¹' W) = C.law.μ.real W from
      congrArg ENNReal.toReal (C.push.measure_preimage mw.nullMeasurableSet)))
    apply measureReal_mono _ (measure_ne_top (γ m) _)
    intro w hw
    exact (sub _ (C.good y hy)).2 ((C.section_iff w hw.1 y hy).mp hw.2)

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
theorem unique_from_reverse_cuts (F : FBM.{0} (1/2)) (P Q : Measure (ℕ → X))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (γ : ∀ n : ℕ, Measure (Fin n → X)) [∀ n, IsProbabilityMeasure (γ n)]
    (A : ∀ n : ℕ, Set ((Fin n → X) × (ℕ → X))) (ma : ∀ n, MeasurableSet (A n))
    (u : ∀ n, prefixUpdateKernel (γ n) (A n) ∘ₘ P.map (initialSplit n) = P.map (initialSplit n))
    (v : ∀ n, prefixUpdateKernel (γ n) (A n) ∘ₘ Q.map (initialSplit n) = Q.map (initialSplit n))
    (cuts : ReverseCuts P Q γ A) : P = Q :=
  unique_from_suffix_prices P Q γ A ma u v (cuts.box F).price

#print axioms ReverseCuts.box
#print axioms unique_from_reverse_cuts
end KiwiLean.R033
