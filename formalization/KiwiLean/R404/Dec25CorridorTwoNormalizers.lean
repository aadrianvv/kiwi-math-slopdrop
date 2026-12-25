import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! No assumption that the two microscopic normalizers coincide.
Only an actual common lower bound on both is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor

theorem two_normalizers {a b d f c A B:ℝ}(cp:0<c)(cb:c≤b)(cf:c≤f)
    (dn:0≤d)(df:d≤f)(numerator:|a-d|≤A)(denominator:|b-f|≤B):
    |a/b-d/f|≤(A+B)/c:=by
  have bp:=cp.trans_le cb
  have fp:=cp.trans_le cf
  have s:0≤d/f:=div_nonneg dn fp.le
  have u:d/f≤1:=(div_le_one fp).mpr df
  have ident:a/b-d/f=((a-d)+(d/f)*(f-b))/b:=by field_simp;ring
  rw [ident,abs_div,abs_of_pos bp]
  apply div_le_div₀ (by exact add_nonneg ((abs_nonneg _).trans numerator) ((abs_nonneg _).trans denominator))
    _ cp cb
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg s,abs_sub_comm f b]
  exact add_le_add numerator ((mul_le_mul_of_nonneg_right u (abs_nonneg _)).trans (by simpa only [one_mul] using denominator))

#print axioms two_normalizers
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
