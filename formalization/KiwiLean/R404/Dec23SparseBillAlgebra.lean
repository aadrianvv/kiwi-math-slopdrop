import KiwiLean.R404.TriangularEuclideanDisk
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Scale-correct physical atom test for the five finite-aperture errors.
In particular the outer area enters only as an area ratio times the fine
occupation error; the cap may be fixed at one when the root core shrinks. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Real

theorem normalize_sparse_five_prices {R i w X Y bad EI EW T S L e crop guard near:ℝ}
    (rp:0<R)(ip:0< i)(lp:0≤L)
    (raw:|R^(-volumeExponent)*i*X-Y|≤
        R^(-volumeExponent)*(i*bad)+R^(-volumeExponent)*EI+2*T+
        (L*R^(-volumeExponent)/4)*EW+L*(R^(-volumeExponent))^2*S)
    (price:R^armExponent*bad≤crop)
    (root:R^(-volumeExponent)*EI≤ i/R^2*e)(outer:R^(-volumeExponent)*EW≤w/R^2*e)
    (coarse:R^2/i*T≤guard)(pairs:R^2/i*((R^(-volumeExponent))^2*S)≤near):
    |R^armExponent*X-(R^2/i)*Y|≤crop+e+2*guard+(L/4)*(w/i)*e+L*near:=by
  have sc:(R^2/i)*(R^(-volumeExponent)*i)=R^armExponent:=by
    calc _=R^2*R^(-volumeExponent):=by field_simp [ip.ne']
         _=_:=by rw [←Real.rpow_two,←Real.rpow_add rp];norm_num [armExponent,volumeExponent]
  have pos:0≤R^2/i:=div_nonneg (sq_nonneg _) ip.le
  have I:(R^2/i)*(i/R^2)=1:=by field_simp [ip.ne',rp.ne']
  have W:(R^2/i)*(w/R^2)=w/i:=by field_simp [ip.ne',rp.ne']
  have X₀:(R^2/i)*(R^(-volumeExponent)*(i*bad))≤crop:=by
    calc _=((R^2/i)*(R^(-volumeExponent)*i))*bad:=by ring
         _≤crop:=by rw [sc];exact price
  have pI:(R^2/i)*(R^(-volumeExponent)*EI)≤e:=by
    calc _ ≤ (R^2/i)*(i/R^2*e):=mul_le_mul_of_nonneg_left root pos
         _ = e:=by rw [←mul_assoc,I,one_mul]
  have pW:(R^2/i)*(R^(-volumeExponent)*EW)≤w/i*e:=by
    calc _ ≤ (R^2/i)*(w/R^2*e):=mul_le_mul_of_nonneg_left outer pos
         _ = w/i*e:=by rw [←mul_assoc,W]
  calc _ = (R^2/i)*|R^(-volumeExponent)*i*X-Y|:=by
         calc _ = |(R^2/i)*(R^(-volumeExponent)*i*X-Y)|:=by rw [mul_sub,←mul_assoc,sc]
              _ = _ :=by rw [abs_mul,abs_of_nonneg pos]
       _ ≤ _ :=by
         apply (mul_le_mul_of_nonneg_left raw pos).trans
         have E:=add_le_add (add_le_add (add_le_add (add_le_add X₀ pI)
           (mul_le_mul_of_nonneg_left coarse (by norm_num:(0:ℝ)≤2)))
           (mul_le_mul_of_nonneg_left pW (div_nonneg lp (by norm_num:(0:ℝ)≤4)))) (mul_le_mul_of_nonneg_left pairs lp)
         linarith only [E]

#print axioms normalize_sparse_five_prices
end KiwiLean.R404.Triangular.RecordCross
end
