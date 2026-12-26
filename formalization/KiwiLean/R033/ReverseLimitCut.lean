import KiwiLean.R033.SignedReverseLimit
import KiwiLean.R033.ReverseCuts

/-! A uniqueness criterion phrased entirely in terms of prefix
identification, resampling invariance and weak convergence of the two
physical tail laws. No overlap or posterior estimate is an input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal MeasureTheory Topology
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    [HasOuterApproxClosed Y]

def ReverseTailLimit (F : FBM.{0} (1/2)) (P : Measure (ℕ → X))
    (m : ℕ) (s : ℝ) (f : ℝ → ℝ) (encode : (ℕ → X) → Y) (y : Y → ℝ → ℝ) : Prop :=
  ∃ (μ : ProbabilityMeasure Y) (Q : ℕ → ProbabilityMeasure Y),
    MeasurePreserving (encode ∘ suffixAt m) P (μ : Measure Y) ∧ Tendsto Q atTop (𝓝 μ) ∧
    ∀ w : ℝ, 0 ≤ w → ∀ᶠ k in atTop, Nonempty (ReverseObservation F (Q k) s f y w)

structure ReverseLimitCut (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] (F : FBM.{0} (1/2)) (P Q : Measure (ℕ → X))
    {m : ℕ} (γ : Measure (Fin m → X)) (A : Set ((Fin m → X) × (ℕ → X))) where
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
  encode : (ℕ → X) → Y
  measurable : Measurable encode
  tail : Y → ℝ → ℝ
  eval : ∀ t, Continuous (fun z => tail z t)
  left : ReverseTailLimit F P m (log a) wall encode tail
  right : ReverseTailLimit F Q m (log a) wall encode tail
  H : Set (Fin m → X)
  meas : MeasurableSet H
  full : ∀ᵐ w ∂γ, w ∈ H
  section_iff : ∀ w ∈ H, ∀ y, (w,y) ∈ A ↔ read w ∈ reverseSection law wall (tail (encode y))

theorem unique_reverse_tail_limits (F : FBM.{0} (1/2)) (P Q : Measure (ℕ → X))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (γ : ∀ n : ℕ, Measure (Fin n → X)) [∀ n, IsProbabilityMeasure (γ n)]
    (A : ∀ n : ℕ, Set ((Fin n → X) × (ℕ → X))) (ma : ∀ n, MeasurableSet (A n))
    (u : ∀ n, prefixUpdateKernel (γ n) (A n) ∘ₘ P.map (initialSplit n) = P.map (initialSplit n))
    (v : ∀ n, prefixUpdateKernel (γ n) (A n) ∘ₘ Q.map (initialSplit n) = Q.map (initialSplit n))
    (cuts : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ Nonempty (ReverseLimitCut Y F P Q (γ m) (A m))) :
    P = Q := by
  apply unique_from_reverse_cuts F P Q γ A ma u v
  intro ε ep
  obtain ⟨J,D,jp,dp,lim⟩ := signed_reverse_limit F ep
  refine ⟨J,D,jp,dp,fun n => ?_⟩
  obtain ⟨m,le,⟨C⟩⟩ := cuts n
  let G := {z | goodReverseSuffix (log C.a) (log C.b) J D (1/2) C.wall (C.tail z)}
  let E := C.encode ⁻¹' G
  have bound (T : Measure (ℕ → X)) (h : ReverseTailLimit F T m (log C.a) C.wall C.encode C.tail) :
      MeasurableSet E ∧ T.real (suffixAt m ⁻¹' Eᶜ) ≤ ε := by
    obtain ⟨μ,L,push,weak,obs⟩ := h
    obtain ⟨mg,cost⟩ := lim weak (log C.a) (log C.b) C.wall C.tail C.eval obs
    exact ⟨C.measurable mg,(congrArg ENNReal.toReal (push.measure_preimage mg.compl.nullMeasurableSet)).trans_le cost⟩
  obtain ⟨mg,p⟩ := bound P C.left
  exact ⟨m,le,E,mg,p,(bound Q C.right).2,⟨⟨C.a,C.b,C.pos,C.wide,C.law,C.read,C.push,
    C.wall,C.cont,C.nonneg,C.tail ∘ C.encode,fun _ h => h,C.H,C.meas,C.full,
    fun w hw y _ => C.section_iff w hw y⟩⟩⟩

#print axioms unique_reverse_tail_limits
end KiwiLean.R033
