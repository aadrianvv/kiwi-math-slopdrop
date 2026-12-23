import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PerturbationLaurent

/-! Clear the denominator of the genuine physical Fourier Laurent
polynomials at the exact stereographic frame. No arithmetic certificate
is assumed in identifying these polynomials. -/
namespace KiwiLean.S0002.PackedPhysicalFourier
open DenseLaurent PackedFrameData PackedQPolynomial LaurentPolynomial Complex StereographicFrame PerturbationClear
noncomputable section

def chartE (p q : ℝ) : Vec := divide (E p q) (D p q)
def chartG (p q : ℝ) : Vec := divide (G p q) (D p q)
def chartN (p q : ℝ) : Vec := divide (N p q) (D p q)
def M (p q : ℝ) : ℝ := ((MC:ℤ):ℝ)*D p q^24

lemma coord_scale (p q : ℝ) (i : Fin 3) :
  evalL p q (coordL i)=evalL p q denomL * PhysicalFourier.X (chartE p q) (chartG p q) i := by
  have hd : D p q≠0 := (D_pos p q).ne'
  rw [eval_coordL,eval_denomL]
  unfold PhysicalFourier.X chartE chartG divide CircleLaurent.circleCoordinate
  simp only [mul_add,←mul_assoc,←map_mul]
  have he : (((2*D p q:ℝ):ℂ)*(((E p q i / D p q:ℝ):ℂ)-((G p q i / D p q:ℝ):ℂ)*I)/2)=
      (E p q i:ℂ)-(G p q i:ℂ)*I := by push_cast; field_simp [show (D p q:ℂ)≠0 by exact_mod_cast hd]
  have hg : (((2*D p q:ℝ):ℂ)*(((E p q i / D p q:ℝ):ℂ)+((G p q i / D p q:ℝ):ℂ)*I)/2)=
      (E p q i:ℂ)+(G p q i:ℂ)*I := by push_cast; field_simp [show (D p q:ℂ)≠0 by exact_mod_cast hd]
  simp only [← mul_div_assoc,he,hg]

lemma normal_scale (p q : ℝ) (i : Fin 3) :
  evalL p q (normalL i)=evalL p q denomL * C (chartN p q i:ℂ) := by
  rw [eval_normalL,eval_denomL,←map_mul]
  congr 1
  unfold chartN divide
  push_cast
  field_simp [show (D p q:ℂ)≠0 by exact_mod_cast (D_pos p q).ne']

lemma two_half : (2:Λ)*C (1/2:ℂ)=1 := by
  rw [show (2:Λ)=C (2:ℂ) from (map_natCast (C : ℂ →+* Λ) 2).symm,←map_mul]
  norm_num
lemma thousand_scale : (1000:Λ)*C (1/1000:ℂ)=1 := by
  rw [show (1000:Λ)=C (1000:ℂ) from (map_natCast (C : ℂ →+* Λ) 1000).symm,←map_mul]
  norm_num

lemma eval_denomM (p q : ℝ) : 1000*2^6*(evalL p q denomL)^24=C (M p q:ℂ) := by
  rw [eval_denomL,←map_pow,show (1000:Λ)=C (1000:ℂ) from (map_natCast (C : ℂ →+* Λ) 1000).symm,show (2:Λ)=C (2:ℂ) from (map_natCast (C : ℂ →+* Λ) 2).symm,←map_pow,←map_mul,←map_mul]
  unfold M MC
  push_cast
  ring

lemma eval_Fnum (p q : ℝ) : evalL p q Fnum=C (M p q:ℂ)*PhysicalFourier.Fpoly (chartE p q) (chartG p q) := by
  unfold Fnum
  rw [eval_fAccum,eval_Rraw,eval_Traw]
  simp_rw [coord_scale]
  rw [clear_actual_f _ _ _ two_half thousand_scale,eval_denomM]
  rfl
lemma eval_Anum (p q : ℝ) : evalL p q Anum=C (M p q:ℂ)*PhysicalFourier.Apoly (chartE p q) (chartG p q) (chartN p q) := by
  unfold Anum
  rw [eval_aAccum,eval_Rraw,eval_Traw,eval_Draw,eval_DTraw]
  simp_rw [coord_scale,normal_scale]
  rw [clear_actual_a _ _ _ two_half thousand_scale,eval_denomM]
  rfl
end
end KiwiLean.S0002.PackedPhysicalFourier
