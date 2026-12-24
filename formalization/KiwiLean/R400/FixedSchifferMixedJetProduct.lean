import KiwiLean.R400.FixedSchifferCompactSolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative product control for the mixed Fourier input norm

For a product F G, all terms in each first or mixed partial have
one factor from the jet of F and one from G. Thus a quadratic
bound for the first jet multiplies a uniform bound for the second.
The explicit sum of coefficients is the exact mixed Fourier operator
used by the compact Beltrami solve.
-/

namespace KiwiLean.R400.FixedSchifferMixedJetProduct

open Complex Filter
open scoped ContDiff Topology
open FixedSchifferCompactSolve FixedSchifferAxisFourier
noncomputable section

abbrev Plane := ℝ×ℝ

def MixedJetBound (f : Plane→ℂ) (p : Plane) (M : ℝ) : Prop :=
  ‖f p‖≤M ∧ ‖realPartialX f p‖≤M ∧ ‖realPartialY f p‖≤M ∧
    ‖realPartialY (realPartialX f) p‖≤M

private theorem product_direction {f g : Plane→ℂ} {p : Plane}
    (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g p) (u : Plane) :
    fderiv ℝ (fun z => f z*g z) p u =
      fderiv ℝ f p u*g p+f p*fderiv ℝ g p u := by
  have through := df.hasFDerivAt.mul dg.hasFDerivAt
  change HasFDerivAt (fun z => f z*g z) _ p at through
  rw [through.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

private theorem partialX_contDiffAt {f : Plane→ℂ} {p : Plane} (c : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (realPartialX f) p :=
  (ContinuousLinearMap.apply ℝ ℂ ((1:ℝ),0)).contDiff.contDiffAt.comp p
    (c.fderiv_right (by norm_num))

theorem mixed_partial_product {f g : Plane→ℂ} {p : Plane}
    (cf : ContDiffAt ℝ 2 f p) (cg : ContDiffAt ℝ 2 g p) :
    realPartialY (realPartialX (fun z => f z*g z)) p =
      realPartialY (realPartialX f) p*g p+realPartialX f p*realPartialY g p+
        realPartialY f p*realPartialX g p+f p*realPartialY (realPartialX g) p := by
  have eq : realPartialX (fun z => f z*g z) =ᶠ[nhds p]
      (fun z => realPartialX f z*g z+f z*realPartialX g z) := by
    filter_upwards [cf.eventually (by norm_num),cg.eventually (by norm_num)] with z fz gz
    exact product_direction (fz.differentiableAt (by norm_num))
      (gz.differentiableAt (by norm_num)) (1,0)
  have dfx := (partialX_contDiffAt cf).differentiableAt one_ne_zero
  have dgx := (partialX_contDiffAt cg).differentiableAt one_ne_zero
  have df := cf.differentiableAt (by norm_num)
  have dg := cg.differentiableAt (by norm_num)
  change fderiv ℝ (realPartialX (fun z => f z*g z)) p (0,1) = _
  have dSum := (dfx.hasFDerivAt.mul dg.hasFDerivAt).add
    (df.hasFDerivAt.mul dgx.hasFDerivAt)
  change HasFDerivAt (fun z => realPartialX f z*g z+f z*realPartialX g z) _ p at dSum
  rw [eq.fderiv_eq (𝕜:=ℝ),dSum.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,realPartialY]
  ring

theorem mixed_aux_product_bound {f g : Plane→ℂ} {p : Plane} {M N : ℝ}
    (cf : ContDiffAt ℝ 2 f p) (cg : ContDiffAt ℝ 2 g p) (Mnon : 0≤M)
    (hf : MixedJetBound f p M) (hg : MixedJetBound g p N) :
    ‖mixedAuxProfile (fun z => f z*g z) p‖≤
      (1+4*‖twoPi⁻¹‖+4*‖twoPi⁻¹‖^2)*(M*N) := by
  have df := cf.differentiableAt (by norm_num)
  have dg := cg.differentiableAt (by norm_num)
  have mulBound {a b : ℂ} (ha : ‖a‖≤M) (hb : ‖b‖≤N) : ‖a*b‖≤M*N := by
    rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) Mnon
  have b0 := mulBound hf.1 hg.1
  have bX : ‖realPartialX (fun z => f z*g z) p‖≤2*(M*N) := by
    change ‖fderiv ℝ (fun z => f z*g z) p (1,0)‖≤_
    rw [product_direction df dg]
    exact (norm_add_le _ _).trans ((add_le_add (mulBound hf.2.1 hg.1)
      (mulBound hf.1 hg.2.1)).trans_eq (by ring))
  have bY : ‖realPartialY (fun z => f z*g z) p‖≤2*(M*N) := by
    change ‖fderiv ℝ (fun z => f z*g z) p (0,1)‖≤_
    rw [product_direction df dg]
    exact (norm_add_le _ _).trans ((add_le_add (mulBound hf.2.2.1 hg.1)
      (mulBound hf.1 hg.2.2.1)).trans_eq (by ring))
  have bXY : ‖realPartialY (realPartialX (fun z => f z*g z)) p‖≤4*(M*N) := by
    rw [mixed_partial_product cf cg]
    let A := realPartialY (realPartialX f) p*g p
    let B := realPartialX f p*realPartialY g p
    let C := realPartialY f p*realPartialX g p
    let D := f p*realPartialY (realPartialX g) p
    change ‖A+B+C+D‖≤_
    calc
      _ ≤ ‖A+B+C‖+‖D‖ := norm_add_le _ _
      _ ≤ (‖A+B‖+‖C‖)+‖D‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := by
        have a : ‖A‖≤M*N := mulBound hf.2.2.2 hg.1
        have b : ‖B‖≤M*N := mulBound hf.2.1 hg.2.2.1
        have c : ‖C‖≤M*N := mulBound hf.2.2.1 hg.2.1
        have d : ‖D‖≤M*N := mulBound hf.1 hg.2.2.2
        linarith
  let G : Plane→ℂ := fun z => f z*g z
  let u := twoPi⁻¹
  have binner : ‖realPartialY G p+u*realPartialY (realPartialX G) p‖ ≤
      2*(M*N)+‖u‖*(4*(M*N)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add bY (mul_le_mul_of_nonneg_left bXY (norm_nonneg _))
  change ‖(G p+u*realPartialX G p)+u*(realPartialY G p+u*realPartialY (realPartialX G) p)‖≤_
  calc
    _ ≤ ‖G p+u*realPartialX G p‖+‖u*(realPartialY G p+u*realPartialY (realPartialX G) p)‖ :=
      norm_add_le _ _
    _ ≤ (‖G p‖+‖u*realPartialX G p‖)+‖u*(realPartialY G p+u*realPartialY (realPartialX G) p)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ M*N+‖u‖*(2*(M*N))+‖u‖*(2*(M*N)+‖u‖*(4*(M*N))) := by
      rw [norm_mul u (realPartialX G p),norm_mul u (realPartialY G p+u*realPartialY (realPartialX G) p)]
      exact add_le_add (add_le_add b0 (mul_le_mul_of_nonneg_left bX (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left binner (norm_nonneg _))
    _ = _ := by change _=(1+4*‖u‖+4*‖u‖^2)*(M*N); ring

end
end KiwiLean.R400.FixedSchifferMixedJetProduct
