import KiwiLean.R404.Dec24ShapeReferenceSequence
import KiwiLean.R404.Dec24ShapeJointLawContinuity

/-! K1613, §3: apply testwise diagonal continuity to genuine positive
exact-size reference sequences, whose tilt and mass equal their target
parameters exactly at each index. Their scales diverge for every
moving parameter sequence in a compact interior window. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

abbrev ShapeParameter := ℝ × Set.Ioi (0:ℝ)

theorem continuous_exactShapeKernel (llt : Shape.ScalarLLT)
    (Q : ShapeParameter→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)))
    (univlim : ∀ t : ShapeParameter, ∀ s : ShapeExactSequence t.1 t.2.val, Tendsto s.law atTop (𝓝 (Q t))) :
    Continuous Q := by
  choose ref rb rs rg using fun t : ShapeParameter => exists_shapeReferenceSequence llt t.1 t.2.val t.2.property
  let P (t : ShapeParameter) (i : ℕ) := (ref t).law i
  apply Shape.continuous_of_testwise_diagonal Q P (fun t => univlim t (ref t))
  intro x y m hx hm
  let R (i : ℕ) := (ref (x i)).R (m i)
  let p (i : ℕ) := (ref (x i)).p (m i)
  let n (i : ℕ) := (ref (x i)).n (m i)
  have rp (i : ℕ) : 0<R i := (ref (x i)).positiveR _
  have vlim : Tendsto (fun i => (x i).2.val) atTop (𝓝 y.2.val) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto y).comp hx
  have biaslim : Tendsto (fun i => (x i).1) atTop (𝓝 y.1) := (continuous_fst.tendsto y).comp hx
  have rLarge : Tendsto R atTop atTop := by
    apply tendsto_atTop.2
    intro T
    let U := max T 1
    have Upos : 0<U := zero_lt_one.trans_le (le_max_right _ _)
    have big : Tendsto (fun i => (m i:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm)
    filter_upwards [vlim.eventually (gt_mem_nhds (show y.2.val<y.2.val+1 by linarith)),
      big.eventually (eventually_gt_atTop ((y.2.val+1)*U^volumeExponent))] with i hi hb
    by_contra ht
    have rU : R i≤U := (lt_of_not_ge ht).le.trans (le_max_left _ _)
    have H := rg (x i) (m i)
    change (m i:ℝ)+1≤(x i).2.val*(R i)^volumeExponent at H
    have hpower := Real.rpow_le_rpow (rp i).le rU volumeExponent_pos.le
    have yp : (0:ℝ)<y.2.val := y.2.property
    have hm' := mul_le_mul hi.le hpower (Real.rpow_nonneg (rp i).le _) (by linarith)
    linarith
  let s : ShapeExactSequence y.1 y.2.val :=
    ⟨R,p,n,rp,rLarge,biaslim.congr (fun i => (rb (x i) (m i)).symm),
      vlim.congr (fun i => (rs (x i) (m i)).symm),fun i => (ref (x i)).positive (m i)⟩
  exact univlim y s

#print axioms continuous_exactShapeKernel
end KiwiLean.R404.Triangular
end
