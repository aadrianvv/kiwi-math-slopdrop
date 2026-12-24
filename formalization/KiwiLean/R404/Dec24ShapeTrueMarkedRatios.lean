import KiwiLean.R404.Dec24ShapeTwoPathActual
import KiwiLean.R404.Dec24ShapeRoamingTransfer
import KiwiLean.R404.Dec24ShapeReferenceSequence
import KiwiLean.R404.Dec24ShapeScalarMovingAtom

/-! Literal compact spatial moments at an exactly observed mass, through
every raw bias sequence. The proof uses a single positive scalar
denominator and the independently smoothed *true* marked numerator. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology
open RectangleCrossing

theorem marked_exact_ratios_from_ordinary (llt:Shape.ScalarLLT) {lam v:ℝ} (vp:0<v)
    (sides:∀s:ℕ,0<s→CrosscutTwoSides s) (fisher:∀P:NearCriticalSpatialPath lam,UniformOrdinaryFisher P.p)
    (spatial:∀P:Bool→NearCriticalSpatialPath lam,∃T:ℝ,SpatialFiniteTailBound P T ∧
      (∀L:ℝ,∃K≥L,GoodSpatialCutoff P K) ∧ ∀j,HasWindowShellEstimates (P j))
    {m:ℕ} (φ:Fin m→(ℝ×ℝ)→ᵇℝ≥0) (comp:∀i,HasCompactSupport (φ i)) :
    ∃A:ℝ,∀s:ShapeExactSequence lam v,
      Tendsto (fun i=>markedAtom φ (s.p i) (s.R i) (s.n i)/fullVolumeMass (s.p i) (s.n i)) atTop (𝓝 A) := by
  by_cases mp:0<m
  · obtain ⟨B,hB⟩:=marked_roaming_transfer (exists_shapeExactSequence llt lam v vp)
      (fun p R n=>R^(armExponent+volumeExponent)*markedAtom φ p R n) (by
        intro P r rp large n size
        obtain ⟨T,tail,good,scalar⟩:=spatial P
        exact two_paths_true_marked_atom vp P tail good sides (fun j=>fisher (P j)) scalar mp φ comp r rp large n size)
    obtain ⟨C,cp,hC⟩:=scalar_moving_positive_atom llt lam v vp
    refine ⟨B/C,fun s=>((hB s).div (hC s) cp.ne').congr (fun i=>?_ )⟩
    exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos (s.positiveR i) _).ne'
  · have eq:m=0:=by omega
    subst m
    refine ⟨1,fun s=>tendsto_const_nhds.congr (fun i=>?_ )⟩
    have H:markedAtom φ (s.p i) (s.R i) (s.n i)=fullVolumeMass (s.p i) (s.n i):=by
      simp [markedAtom,shapeTestProd,fullVolumeMass]
    rw [H,div_self (s.positive i).ne']

#print axioms marked_exact_ratios_from_ordinary
end KiwiLean.R404.Triangular
end
