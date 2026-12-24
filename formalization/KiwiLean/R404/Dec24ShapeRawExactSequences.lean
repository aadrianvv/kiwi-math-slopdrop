import KiwiLean.R404.Dec24ShapeExactSequence
import KiwiLean.R404.Dec24ShapeScalarCompact

/-! No positivity premise on the conditioning atoms is required for raw
sequences. Initial zero-probability experiments can be assigned a fixed
dummy law; their finite prefix has no influence on the conclusion. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem raw_eventually_positive (llt:ScalarLLT) {lam v:ℝ} (vp:0<v)
    (R:ℕ→ℝ) (p:ℕ→Set.Icc (0:ℝ) 1) (n:ℕ→ℕ)
    (large:Tendsto R atTop atTop)
    (bias:Tendsto (fun i=>((p i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 lam))
    (size:Tendsto (fun i=>(n i:ℝ)/(R i)^volumeExponent) atTop (𝓝 v)):
    ∀ᶠ i in atTop,0<R i ∧ 0<fullVolumeMass (p i) (n i):=by
  obtain ⟨l,lp,L⟩:=scalar_lower_on_window llt (Λ:=|lam|+1) (u:=v/2) (v:=2*v)
    (by positivity) (half_pos vp) (by positivity)
  have ab := (continuous_abs.tendsto lam).comp bias
  filter_upwards [large.eventually L,large.eventually_gt_atTop (0:ℝ),
    ab.eventually (Iio_mem_nhds (show |lam| < |lam|+1 by linarith)),
    size.eventually (Ioo_mem_nhds (half_lt_self vp) (show v<2*v by linarith only [vp]))]
    with i lower rp tilt mass
  change |((p i:ℝ)-1/2)*(R i)^(3/4:ℝ)| < |lam|+1 at tilt
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)] at tilt
  have powpos:=Real.rpow_pos_of_pos rp volumeExponent
  exact ⟨rp,(mul_pos lp (Real.rpow_pos_of_pos rp _)).trans_le
    (lower (p i) tilt.le (n i) ((le_div_iff₀ powpos).mp mass.1.le) ((div_le_iff₀ powpos).mp mass.2.le))⟩

/-- A total notation for the literal law. The delta at the zero measure is
used only when conditioning is undefined, never as an assumption. -/
def totalExactShapeLaw (p:Set.Icc (0:ℝ) 1) (n:ℕ) (R:ℝ) :
    ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)):=
  if pos:0<fullVolumeMass p n then exactShapeWeakLaw p n R pos
  else ⟨Measure.dirac 0,inferInstance⟩

theorem totalExactShapeLaw_of_pos (p:Set.Icc (0:ℝ) 1) (n:ℕ) (R:ℝ) (h:0<fullVolumeMass p n) :
    totalExactShapeLaw p n R = exactShapeWeakLaw p n R h := by
  unfold totalExactShapeLaw
  exact dite_eq_left h

theorem raw_common_weak_limit (llt:ScalarLLT) {lam v:ℝ} (vp:0<v)
    {Q:ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    (common:∀s:ShapeExactSequence lam v,Tendsto s.law atTop (𝓝 Q))
    (R:ℕ→ℝ) (p:ℕ→Set.Icc (0:ℝ) 1) (n:ℕ→ℕ)
    (large:Tendsto R atTop atTop)
    (bias:Tendsto (fun i=>((p i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 lam))
    (size:Tendsto (fun i=>(n i:ℝ)/(R i)^volumeExponent) atTop (𝓝 v)):
    Tendsto (fun i=>totalExactShapeLaw (p i) (n i) (R i)) atTop (𝓝 Q):=by
  obtain ⟨N,hN⟩:=eventually_atTop.1 (raw_eventually_positive llt vp R p n large bias size)
  let g (i:ℕ):=max i N
  have gp (i:ℕ):N≤g i:=le_max_right _ _
  have gL:Tendsto g atTop atTop:=tendsto_atTop.2 fun k=>
    (eventually_ge_atTop k).mono (fun i hi=>hi.trans (le_max_left i N))
  let s:ShapeExactSequence lam v:=⟨R ∘ g,p ∘ g,n ∘ g,fun i=>(hN _ (gp i)).1,large.comp gL,
    bias.comp gL,size.comp gL,fun i=>(hN _ (gp i)).2⟩
  apply (common s).congr'
  filter_upwards [eventually_ge_atTop N] with i hi
  have gi:g i=i:=max_eq_left hi
  calc
    _ = totalExactShapeLaw (p (g i)) (n (g i)) (R (g i)) := by
      exact (totalExactShapeLaw_of_pos _ _ _ (hN _ (gp i)).2).symm
    _ = _ := by rw [gi]

#print axioms raw_eventually_positive
#print axioms raw_common_weak_limit
end KiwiLean.R404.Triangular.Shape
end
