# S0002 reduced-base symmetric grid, source checkpoint
Strict support: PackedSmallFactor and PackedDifferenceEven; grid batch sources and final assembler require replay. Base is now 2^365 after exact factor removal, 49 nonnegative evaluation points, reflected negative grid.

## PackedSmallFactor.lean (SHA-256 41b60539b003b0ebbd85107a3f6a9f05447c46747756a294bfccd1395b2f4b4b)
```lean
import KiwiLean.S0002.PackedQBounds
import KiwiLean.S0002.PackedOuterDegree

/-! Divide out the exact common factor introduced by the homogeneous
Bernstein denominator. The smaller packed base keeps all numeric grid
proofs substantially cheaper, while checking the same literal difference. -/
namespace KiwiLean.S0002.PackedSmallFactor
open DensePolyCertificate DensePolyBounds PackedQPolynomial PackedQBounds OuterPolynomial

def factor : ℤ := 444578592283428041483027157614592
def smallDen : ℤ := 5201657569612922880000000
def Bsmall : ℕ := 2^365

lemma row_scale_add (k : ℤ) (a b : Row) : scaleRow k (addRow a b)=addRow (scaleRow k a) (scaleRow k b) := by
  induction a generalizing b with
  | nil=>rfl
  | cons a as ih=>cases b with
    | nil=>rfl
    | cons b bs=>simp only [scaleRow,addRow,List.map_cons] at ih ⊢;rw [ih,mul_add]
lemma poly_scale_add (k : ℤ) (a b : Poly) : scalePoly k (addPoly a b)=addPoly (scalePoly k a) (scalePoly k b) := by
  induction a generalizing b with
  | nil=>rfl
  | cons a as ih=>cases b with
    | nil=>rfl
    | cons b bs=>simp only [scalePoly,addPoly,List.map_cons,row_scale_add] at ih ⊢;rw [ih]
lemma row_scale_scale (k l : ℤ) (a : Row) : scaleRow k (scaleRow l a)=scaleRow (k*l) a := by
  simp [scaleRow,List.map_map,Function.comp_def,mul_assoc]
lemma poly_scale_scale (k l : ℤ) (a : Poly) : scalePoly k (scalePoly l a)=scalePoly (k*l) a := by
  simp [scalePoly,List.map_map,Function.comp_def,row_scale_scale]

def candidateSmallAcc : List HomogeneousBridge.Term→Poly
  | []=>[]
  | (i,j,a)::ts=>addPoly
    (scalePoly ((a*(24:ℤ)^(2*i+3*j))/factor) (mulPoly (mulPoly (powPoly Rnormal i) (powPoly Tnormal j)) (powPoly PackedFrameData.Dp (48-4*i-6*j))))
    (candidateSmallAcc ts)
def diffSmall := addPoly (scalePoly smallDen Qnum) (scalePoly (-(Laurent.W*MC^2)) (candidateSmallAcc HomogeneousInput.terms))

def divValid (ts : List HomogeneousBridge.Term) : Bool := ts.all (fun ⟨i,j,a⟩=>decide (factor∣a*(24:ℤ)^(2*i+3*j)))
set_option maxHeartbeats 0 in
lemma exact_divisibility : divValid HomogeneousInput.terms=true := by decide +kernel
lemma scale_candidate (ts : List HomogeneousBridge.Term) (h : divValid ts=true) :
    scalePoly factor (candidateSmallAcc ts)=candidateAcc ts := by
  induction ts with
  | nil=>rfl
  | cons p ts ih=>
    obtain ⟨i,j,a⟩:=p
    simp only [divValid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [candidateSmallAcc,candidateAcc,poly_scale_add,poly_scale_scale,ih h.2]
    rw [Int.mul_ediv_cancel' h.1]
lemma scale_small : scalePoly factor diffSmall=difference := by
  unfold diffSmall difference Cnum
  rw [poly_scale_add,poly_scale_scale,poly_scale_scale,show factor*smallDen=HomogeneousInput.denominator by decide]
  rw [mul_comm factor (-(Laurent.W*MC^2)),←poly_scale_scale,scale_candidate _ exact_divisibility]
set_option exponentiation.threshold 10000000 in
set_option maxHeartbeats 0 in
lemma small_mass : mass diffSmall<Bsmall := by
  have H : mass difference<factor.natAbs*Bsmall := by
    rw [←difference_run]
    exact differenceE.mass_le.trans_lt (by decide +kernel)
  rw [←scale_small,mass_scale] at H
  by_contra hn
  have hh:=Nat.mul_le_mul_left factor.natAbs (Nat.le_of_not_gt hn)
  exact (not_le_of_gt H) hh
lemma small_degree (y : ℤ) : deg y diffSmall≤96 := by
  have H:=difference_degree y
  rw [←scale_small] at H
  unfold deg at H ⊢
  rw [outer_scale,Polynomial.natDegree_C_mul (show factor≠0 by decide)] at H
  exact H

end KiwiLean.S0002.PackedSmallFactor
```

## PackedDifferenceEven.lean (SHA-256 f1a7d690333530f872d0589fd311106ca692775193fd233058d55ca876ede64e)
```lean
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
```

## PackedFourierIdentityGrid.lean (SHA-256 be94fe621ef7b9413e7247e1c76bb2c94fa0a500f9c99f50715ba51fc2efa41c)
```lean
import KiwiLean.S0002.PackedDifferenceEven
import KiwiLean.S0002.PackedSmallFactor
import KiwiLean.S0002.PackedGridAll

/-! The exact full real polynomial identity from 49 checked nonnegative
points, their sign-reflected partners, and actual univariate root counting.
No two-variable giant packed literal is needed. -/
namespace KiwiLean.S0002.PackedFourierIdentityGrid
open PackedQPolynomial PackedQBounds PackedSmallFactor DensePolyCertificate DensePolyInteger OuterPolynomial
set_option exponentiation.threshold 10000000

lemma grid_nonneg (n : ℕ) (hn : n≤48) : DensePolyInteger.eval (n:ℤ) (Bsmall:ℤ) difference=0 := by
  rw [Numerical.eval_difference]
  simpa only [Bsmall,Nat.cast_pow,Nat.cast_ofNat] using packed_grid_nonnegative n hn

lemma grid_shifted (i : Fin 97) : DensePolyInteger.eval ((i.val:ℤ)-48) (Bsmall:ℤ) difference=0 := by
  by_cases h : 48≤i.val
  · let n:=i.val-48
    have hn : n≤48 := by dsimp [n];omega
    have hs : (i.val:ℤ)-48=(n:ℤ) := by dsimp [n];omega
    rw [hs];exact grid_nonneg n hn
  · let n:=48-i.val
    have hn : n≤48 := by dsimp [n];omega
    have hs : (i.val:ℤ)-48=-(n:ℤ) := by dsimp [n];omega
    rw [hs,PackedQSemantic.integer_difference_even];exact grid_nonneg n hn

theorem difference_zero (p q : ℝ) : evalPoly p q difference=0 := by
  have hgrid : ∀ i:Fin 97, DensePolyInteger.eval ((i.val:ℤ)+(-48)) (Bsmall:ℤ) diffSmall=0 := by
    intro i
    have H := grid_shifted i
    rw [←scale_small, DensePolyInteger.poly_scale] at H
    exact (mul_eq_zero.mp (show factor*DensePolyInteger.eval ((i.val:ℤ)+(-48)) (Bsmall:ℤ) diffSmall=0 by simpa only [sub_eq_add_neg] using H)).resolve_left (by decide : factor≠0)
  have H := outer_shifted_grid_real_zero (B:=Bsmall) (by decide) diffSmall 96 (-48) (small_degree (Bsmall:ℤ)) small_mass hgrid p q
  rw [←scale_small,evalPoly_scale,H,mul_zero]

#print axioms difference_zero
end KiwiLean.S0002.PackedFourierIdentityGrid
```

## ActualChartCertificate.lean (SHA-256 8da9a40332eaf2f849cb295e1cc58b15f110cb22d434981c8662708b5cc2508e)
```lean
import KiwiLean.S0002.PackedQSemantic
import KiwiLean.S0002.PackedFourierIdentityGrid

namespace KiwiLean.S0002.PackedQSemantic
open PhysicalFourier PackedPhysicalFourier

theorem chart_qStar_ge_one_sixth (p q : ℝ) : 1/6≤qStar (chartE p q) (chartG p q) (chartN p q) :=
  chart_qStar_ge_one_sixth_of_zero p q (PackedFourierIdentityGrid.difference_zero p q)

#print axioms chart_qStar_ge_one_sixth
end KiwiLean.S0002.PackedQSemantic
```

## PackedGrid00.lean (SHA-256 d779ec788c483e624a39807d9cd738aef11f25f0970c8b0141d5e9df717c2327)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_0 : Numerical.differenceN 0 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_1 : Numerical.differenceN 1 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_2 : Numerical.differenceN 2 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid01.lean (SHA-256 c61baf6721967a08ec74e5f1d1809c51b6dd4efc4c03904a8c86d4030496cb6e)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_3 : Numerical.differenceN 3 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_4 : Numerical.differenceN 4 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_5 : Numerical.differenceN 5 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid02.lean (SHA-256 2568335c4a68b3caedce78168b2c98f1670d35b69a07b1a1dc4d925a29a092e6)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_6 : Numerical.differenceN 6 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_7 : Numerical.differenceN 7 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_8 : Numerical.differenceN 8 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid03.lean (SHA-256 72070c8ec73cb00503cc72d53a075edcc47e9d5199e898c4cc7b5eb8ba07c1bc)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_9 : Numerical.differenceN 9 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_10 : Numerical.differenceN 10 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_11 : Numerical.differenceN 11 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid04.lean (SHA-256 09d437e515a37e069d22bd7abcbe55cc0b763261149222dc782472dadec6a3ff)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_12 : Numerical.differenceN 12 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_13 : Numerical.differenceN 13 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_14 : Numerical.differenceN 14 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid05.lean (SHA-256 929d9a7ba74af40ec7918797081327525a90c5c2b85baf4edd598354e3e6fe1c)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_15 : Numerical.differenceN 15 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_16 : Numerical.differenceN 16 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_17 : Numerical.differenceN 17 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid06.lean (SHA-256 9e4552c164425d9b859d239b9d19a89467545b6cb848fcf221906ee0f87d9b07)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_18 : Numerical.differenceN 18 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_19 : Numerical.differenceN 19 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_20 : Numerical.differenceN 20 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid07.lean (SHA-256 8b24f765f20dd02fd757e11f9e28432af72992e2ed3c55f937f2acfd45cd0318)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_21 : Numerical.differenceN 21 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_22 : Numerical.differenceN 22 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_23 : Numerical.differenceN 23 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid08.lean (SHA-256 b4693d43c92472e4c74fce1b93577cea018b8e35a359bed94c76edf87f8fe87d)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_24 : Numerical.differenceN 24 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_25 : Numerical.differenceN 25 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_26 : Numerical.differenceN 26 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid09.lean (SHA-256 76e2877bf5db8f4d9735a31902fc457e5c00d2e7834e2abd92d0c5f0e518e906)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_27 : Numerical.differenceN 27 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_28 : Numerical.differenceN 28 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_29 : Numerical.differenceN 29 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid10.lean (SHA-256 cd4adda105d341045237624f91dafa0564d7baa49649f025b37d801022f6f5b7)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_30 : Numerical.differenceN 30 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_31 : Numerical.differenceN 31 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_32 : Numerical.differenceN 32 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid11.lean (SHA-256 cf605b337d064a8d7e7d8c9e850dbe9fa89955c648dabd7d475ff413beb1d633)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_33 : Numerical.differenceN 33 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_34 : Numerical.differenceN 34 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_35 : Numerical.differenceN 35 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid12.lean (SHA-256 d51001412487f33be54e6e847960baf9efbb60ccae22e6e0bb3379f0c01dbdbf)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_36 : Numerical.differenceN 36 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_37 : Numerical.differenceN 37 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_38 : Numerical.differenceN 38 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid13.lean (SHA-256 4fba13581adffacd225d238b20ea980cf4c366fb3cc3f68d8973b7c277d9c15d)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_39 : Numerical.differenceN 39 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_40 : Numerical.differenceN 40 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_41 : Numerical.differenceN 41 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid14.lean (SHA-256 6c54d74d5bd6492a26629c5822dec45aab124f8e2b6ca23fa5e8ddc5ad5ebdeb)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_42 : Numerical.differenceN 42 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_43 : Numerical.differenceN 43 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_44 : Numerical.differenceN 44 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid15.lean (SHA-256 867a73be90ba261de9b9e32cd4664f86cf9969d64267d1d0c20e9876e540e331)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_45 : Numerical.differenceN 45 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_46 : Numerical.differenceN 46 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_47 : Numerical.differenceN 47 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid16.lean (SHA-256 a1c99c18176ae4a28ed72b20fcd224be51c039e80a096d2f15ef5af5b5acd37c)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_48 : Numerical.differenceN 48 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGridAll.lean (SHA-256 df2a70769854ea9206bbae441211b3703c5e3291890b8e979a71e573699f75a8)
```lean
import KiwiLean.S0002.PackedGrid00
import KiwiLean.S0002.PackedGrid01
import KiwiLean.S0002.PackedGrid02
import KiwiLean.S0002.PackedGrid03
import KiwiLean.S0002.PackedGrid04
import KiwiLean.S0002.PackedGrid05
import KiwiLean.S0002.PackedGrid06
import KiwiLean.S0002.PackedGrid07
import KiwiLean.S0002.PackedGrid08
import KiwiLean.S0002.PackedGrid09
import KiwiLean.S0002.PackedGrid10
import KiwiLean.S0002.PackedGrid11
import KiwiLean.S0002.PackedGrid12
import KiwiLean.S0002.PackedGrid13
import KiwiLean.S0002.PackedGrid14
import KiwiLean.S0002.PackedGrid15
import KiwiLean.S0002.PackedGrid16
import Mathlib.Tactic.IntervalCases

namespace KiwiLean.S0002.PackedQPolynomial
theorem packed_grid_nonnegative (n : ℕ) (hn : n≤48) : Numerical.differenceN (n:ℤ) ((2:ℤ)^365)=0 := by
  interval_cases n <;> first exact packed_grid_0 | exact packed_grid_1 | exact packed_grid_2 | exact packed_grid_3 | exact packed_grid_4 | exact packed_grid_5 | exact packed_grid_6 | exact packed_grid_7 | exact packed_grid_8 | exact packed_grid_9 | exact packed_grid_10 | exact packed_grid_11 | exact packed_grid_12 | exact packed_grid_13 | exact packed_grid_14 | exact packed_grid_15 | exact packed_grid_16 | exact packed_grid_17 | exact packed_grid_18 | exact packed_grid_19 | exact packed_grid_20 | exact packed_grid_21 | exact packed_grid_22 | exact packed_grid_23 | exact packed_grid_24 | exact packed_grid_25 | exact packed_grid_26 | exact packed_grid_27 | exact packed_grid_28 | exact packed_grid_29 | exact packed_grid_30 | exact packed_grid_31 | exact packed_grid_32 | exact packed_grid_33 | exact packed_grid_34 | exact packed_grid_35 | exact packed_grid_36 | exact packed_grid_37 | exact packed_grid_38 | exact packed_grid_39 | exact packed_grid_40 | exact packed_grid_41 | exact packed_grid_42 | exact packed_grid_43 | exact packed_grid_44 | exact packed_grid_45 | exact packed_grid_46 | exact packed_grid_47 | exact packed_grid_48
end KiwiLean.S0002.PackedQPolynomial
```

