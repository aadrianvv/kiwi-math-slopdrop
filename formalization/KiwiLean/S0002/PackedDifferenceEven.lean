import KiwiLean.S0002.PackedQSemantic
import KiwiLean.S0002.SpatialReflection
import KiwiLean.S0002.OuterPolynomial

/-! Spatial sign symmetry of the genuine qStar implies the exact integer
polynomial difference is even in its outer variable. Thus each positive
small grid point certifies its negative partner. -/
namespace KiwiLean.S0002.PackedQSemantic
open PackedPhysicalFourier PackedFrameData PackedQPolynomial DensePolyCertificate HomogeneousSquare HomogeneousCell StereographicFrame PhysicalFourier

lemma D_even_outer (p q : ℝ) : D (-p) q=D p q := by unfold D;ring
lemma M_even_outer (p q : ℝ) : M (-p) q=M p q := by unfold M;rw [D_even_outer]
lemma chartR_even_outer (p q : ℝ) : chartR (-p) q=chartR p q := by
  unfold chartR chartN divide rad
  rw [D_even_outer]
  simp [N,neg_div]
lemma chartT_even_outer (p q : ℝ) : chartT (-p) q=chartT p q := by
  unfold chartT chartN divide triple
  rw [D_even_outer]
  simp [N,neg_div]

theorem difference_even_outer (p q : ℝ) : evalPoly (-p) q difference=evalPoly p q difference := by
  simp only [difference,evalPoly_add,evalPoly_scale,eval_Qnum,eval_Cnum,D_even_outer,M_even_outer,
    chartR_even_outer,chartT_even_outer,PhysicalFourier.chart_qStar_even_outer]

set_option maxHeartbeats 1000000 in
lemma integer_difference_even (x y : ℤ) : DensePolyInteger.eval (-x) y difference=DensePolyInteger.eval x y difference := by
  have H := difference_even_outer (x:ℝ) (y:ℝ)
  have hh : ((DensePolyInteger.eval (-x) y difference:ℤ):ℝ)=((DensePolyInteger.eval x y difference:ℤ):ℝ) := by
    simp only [OuterPolynomial.int_poly_real,Int.cast_neg]
    exact H
  exact Int.cast_injective hh

end KiwiLean.S0002.PackedQSemantic
