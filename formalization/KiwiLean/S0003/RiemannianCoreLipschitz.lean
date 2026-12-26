import KiwiLean.S0003.RiemannianCurveRead
/-! Genuine reverse distortion on a nested physical ball: the shortest
paths need not stay in a chart, but *every sufficiently short competitor*
starting in the quarter ball does. Therefore no geodesic/existence or
geodesic convexity hypothesis on the chart is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I:ModelWithCorners ℝ E H} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold I 1 M] in
set_option backward.isDefEq.respectTransparency false in
theorem true_chart_reverse_lipschitz (o:M) (f:M→V) {r:ℝ} (rp:0<r) {K:ℝ≥0}
    (kp:0<K) (smooth:∀x∈ball o (4*r),ContMDiffAt I 𝓘(ℝ,V) 1 f x)
    (bound:∀x∈ball o (4*r),‖mfderiv I 𝓘(ℝ,V) f x‖ₑ≤(K:ℝ≥0∞)) :
    LipschitzOnWith K f (ball o r):=by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_contra! h
  have hp:(0:ℝ)<K:=kp
  have xo:dist x o<r:=hx
  have yo:dist o y<r:=by simpa only [dist_comm o y] using (mem_ball.mp hy)
  have short:dist x y<3*r:=(dist_triangle x o y).trans_lt (by linarith)
  have ratio:dist x y<dist (f x) (f y)/(K:ℝ):=(lt_div_iff₀ hp).mpr (by simpa only [mul_comm] using h)
  obtain ⟨b,xb,bs⟩:=exists_between (lt_min short ratio)
  have bp:0<b:=(dist_nonneg ..).trans_lt xb
  have dh:riemannianEDist I x y<ENNReal.ofReal b:=by
    rw [←IsRiemannianManifold.out (I:=I),edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff bp).2 xb
  obtain ⟨γ,hx',hy',sm,gcost⟩:=exists_lt_of_riemannianEDist_lt dh
  have inside:MapsTo γ (Icc 0 1) (ball o (4*r)):=by
    intro t ht
    have H:=riemannianEDist_le_pathELength (sm.mono (Icc_subset_Icc le_rfl ht.2)) hx'
      (show γ t=γ t from rfl) ht.1
    have E:=H.trans_lt ((pathELength_mono (I:=I) (γ:=γ) le_rfl ht.2).trans_lt gcost)
    rw [←IsRiemannianManifold.out (I:=I),edist_dist] at E
    have bt:dist x (γ t)<b:=(ENNReal.ofReal_lt_ofReal_iff bp).1 E
    apply mem_ball.mpr
    calc
      _ ≤ dist (γ t) x+dist x o:=dist_triangle .. 
      _ < 4*r:=by rw [dist_comm (γ t) x]; have z:=lt_of_lt_of_le bs (min_le_left _ _);linarith
  have path:=curve_reads_metric f smooth bound γ sm inside
  rw [hx',hy',edist_dist] at path
  have ge:=path.trans (mul_le_mul_right gcost.le (K:ℝ≥0∞))
  rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul hp.le] at ge
  have realBound:dist (f x) (f y)≤(K:ℝ)*b:=(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp.le bp.le)).1 ge
  have hsmall:=lt_of_lt_of_le bs (min_le_right _ _)
  have v: b*(K:ℝ)<dist (f x) (f y):=(lt_div_iff₀ hp).1 hsmall
  linarith [mul_comm b (K:ℝ)]

#print axioms true_chart_reverse_lipschitz
end KiwiLean.S0003
