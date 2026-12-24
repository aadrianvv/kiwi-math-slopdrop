import KiwiLean.R404.Dec24ShapePairExactVanish
import KiwiLean.R404.Dec24ShapeScalarMovingAtom
import KiwiLean.R404.Dec24ShapeReferenceSequence
import KiwiLean.R404.Dec23BiasMeshProbability
import KiwiLean.R404.Dec24ShapeDiagonalCutoffAdapter
/-! Normalize the original near-diagonal two-site count by the genuine
positive scalar local limit along one literal reference experiment.
No family of abstract conditional laws is used in this estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ShapeMicroscopic
open Set Filter MeasureTheory ProbabilityTheory Finset Function Metric
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology
open RectangleCrossing
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem diagonal_reference_estimates (llt:Shape.ScalarLLT) {lam v:ℝ} (vp:0<v)
    (sides:∀s:ℕ,0<s→CrosscutTwoSides s)(fisher:∀P:NearCriticalSpatialPath lam,UniformOrdinaryFisher P.p)
    (cofinal:∀P:Bool→NearCriticalSpatialPath lam,∀L:ℝ,∃K≥L,GoodSpatialCutoff P K)
    (scalar:∀P:NearCriticalSpatialPath lam,HasWindowShellEstimates P) (k:ℕ) :
    ∀ε>0,∃j:ℕ,∃s:ShapeExactSequence lam v,∀ᶠ i in atTop,
      (∫μ,KiwiLean.R404.Shape.pairEval (shapeDiagonalCutoff k j) μ ∂(s.law i:Measure (FiniteMeasure ShapeXY)))≤ε:=by
  let P:NearCriticalSpatialPath lam := ⟨nearCriticalProbability lam,fun _=>lam,tendsto_const_nhds,
    nearCriticalProbability_eventually_eq lam⟩
  have arm (L:ℝ):∃K≥L,∃A≥0,∀ᶠ R:ℝ in atTop,∀l:ℕ,0<l→(l:ℝ)≤euclideanCutoffBoxScale K*R/2→
      (siteLaw (P.p R)).real {ω|(l:ℝ≥0∞)≤clusterRadius ω}≤A*(l:ℝ)^(-armExponent):=by
    obtain ⟨K,KL,A,A0,bnd,_⟩:=cofinal (fun _=>P) L
    exact ⟨K,KL,A,A0,bnd false⟩
  obtain ⟨s,sb,ss,many⟩:=exists_shapeReferenceSequence llt lam v vp
  obtain ⟨D,Dpos,lim⟩:=scalar_moving_positive_atom llt lam v vp
  have half:0<D/2:=half_pos Dpos
  have same:∀ᶠ i in atTop,P.p (s.R i)=s.p i:=by
    filter_upwards [s.large.eventually (nearCriticalProbability_eventually_eq lam)] with i hi
    apply Subtype.ext
    change (↑(nearCriticalProbability lam (s.R i)):ℝ)=(s.p i:ℝ)
    rw [hi]
    calc
      _ = 1/2+((s.p i:ℝ)-1/2)*(s.R i)^(3/4:ℝ)*(s.R i)^(-(3/4:ℝ)) :=
        congrArg (fun u:ℝ=>1/2+u*(s.R i)^(-(3/4:ℝ))) (sb i).symm
      _ = _ := by
        rw [Real.rpow_neg (s.positiveR i).le,mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos (s.positiveR i) _).ne',mul_one]
        ring
  intro ε ep
  have epos:0<ε*(D/2):=mul_pos ep half
  have ev:=diagonal_exact_scaled P sides (fisher P) (scalar P) (half_pos vp) (show 0≤2*v by positivity)
    arm k (ε*(D/2)) epos
  obtain ⟨j,hj⟩:=ev.exists
  refine ⟨j,s,?_⟩
  filter_upwards [s.large.eventually hj,same,(lim s).eventually (Ioi_mem_nhds (half_lt_self Dpos)),
    eventually_ge_atTop (1:ℕ)] with i small pEq den i1
  let R:=s.R i
  let n:=s.n i
  let z:=R^(armExponent+volumeExponent)
  have rp:0<R:=s.positiveR i
  have zp:0<z:=Real.rpow_pos_of_pos rp _
  have mass:(n:ℝ)=v*R^volumeExponent:=(div_eq_iff (Real.rpow_pos_of_pos rp _).ne').mp (ss i)
  have n2:2≤n:=by
    have H:=many i
    change (i:ℝ)+1≤v*R^volumeExponent at H
    rw [←mass] at H
    have I : 1≤(i:ℝ):=by exact_mod_cast i1
    have hn:(2:ℝ)≤(n:ℝ):=by linarith only [H,I]
    exact_mod_cast hn
  have low:v/2*R^volumeExponent≤(n:ℝ):=mass ▸ mul_le_mul_of_nonneg_right (half_le_self vp.le) (Real.rpow_nonneg rp.le _)
  have high:(n:ℝ)≤(2*v)*R^volumeExponent:=mass ▸ mul_le_mul_of_nonneg_right (by linarith only [vp]) (Real.rpow_nonneg rp.le _)
  have hq:=small n n2 low high
  rw [pEq] at hq
  rw [show s.law i=exactShapeWeakLaw (s.p i) n R (s.positive i) from rfl,exactShapeWeakLaw_pair_ratio]
  apply (div_le_iff₀ (s.positive i)).mpr
  apply (le_of_mul_le_mul_left (a:=z) _ zp)
  calc
    _ ≤ z*|shapePairAtom (shapeDiagonalCutoff k j) (s.p i) R n|:=mul_le_mul_of_nonneg_left (le_abs_self _) zp.le
    _ ≤ ε*(D/2):=hq
    _ ≤ ε*(z*fullVolumeMass (s.p i) n):=mul_le_mul_of_nonneg_left den.le ep.le
    _ = _ := by ring

#print axioms diagonal_reference_estimates
end KiwiLean.R404.Triangular.ShapeMicroscopic
end
