import KiwiLean.R404.RingOpenAxialSquare
import Mathlib.MeasureTheory.Measure.Hausdorff
/-! Honest applicability of GPS Corollary 4.16: each probe is an OPEN subset of the inner
face, and its Euclidean frontier has finite Hausdorff length (four bounded line pieces).
This lemma does not assert a pivotal limit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set MeasureTheory Real
open scoped ENNReal NNReal Topology
def axialSlant:ℂ:=⟨1/2,Real.sqrt 3/2⟩
def sideLine (b:ℝ)(c w:ℂ):Set ℂ:=(fun t:ℝ=>c+t•w)''Icc (-b) b
theorem finite_sideLine (b:ℝ)(c w:ℂ):(Measure.hausdorffMeasure 1) (sideLine b c w)<⊤:=by
 have lip:LipschitzWith ‖w‖₊ (fun t:ℝ=>c+t•w):=by
   apply LipschitzWith.of_dist_le_mul
   intro x y
   rw [dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.dist_eq]
   exact (mul_comm _ _).le
 refine (lip.hausdorffMeasure_image_le (by norm_num: (0:ℝ)≤1) (Icc (-b) b)).trans_lt ?_
 rw [hausdorffMeasure_real,Real.volume_Icc,ENNReal.rpow_one]
 exact ENNReal.mul_lt_top (by finiteness) (by finiteness)
theorem finite_open_frontier (b:ℝ): (Measure.hausdorffMeasure 1) (frontier (axialOpen b))<⊤:=by
 let W:=sideLine b (b:ℂ) axialSlant ∪ sideLine b (-b:ℂ) axialSlant ∪
   (sideLine b (b•axialSlant) 1 ∪ sideLine b ((-b)•axialSlant) 1)
 have cover:frontier (axialOpen b)⊆W:=by
   intro z hz
   have h:axial z=b:=frontier_lt_subset_eq continuous_axial continuous_const hz
   let x:=z.re-z.im/sqrt 3
   let y:=2*z.im/sqrt 3
   change max |x| |y|=b at h
   have hx:x∈Icc (-b) b:=abs_le.mp ((le_max_left _ _).trans_eq h)
   have hy:y∈Icc (-b) b:=abs_le.mp ((le_max_right _ _).trans_eq h)
   have sp:0<sqrt 3:=by positivity
   have repr:z=(x:ℂ)+y•axialSlant:=by
     apply Complex.ext
     · simp only [Complex.add_re,Complex.ofReal_re,Complex.smul_re,smul_eq_mul,axialSlant,x,y]
       ring
     simp only [Complex.add_im,Complex.ofReal_im,Complex.smul_im,smul_eq_mul,axialSlant,y,zero_add]
     field_simp
   rcases le_total |x| |y| with xy|yx
   · have ey:|y|=b:=(max_eq_right xy).symm.trans h
     have sw:z=y•axialSlant+x•(1:ℂ):=by simpa only [Complex.real_smul, mul_one, add_comm] using repr
     rcases le_or_gt 0 y with yp|yn
     · rw [abs_of_nonneg yp] at ey
       exact Or.inr (Or.inl ⟨x,hx,by simpa only [←ey] using sw.symm⟩)
     rw [abs_of_neg yn] at ey
     have hn:y= -b:=neg_eq_iff_eq_neg.mp ey
     exact Or.inr (Or.inr ⟨x,hx,by simpa only [←hn] using sw.symm⟩)
   · have ex:|x|=b:=(max_eq_left yx).symm.trans h
     rcases le_or_gt 0 x with xp|xn
     · rw [abs_of_nonneg xp] at ex
       exact Or.inl (Or.inl ⟨y,hy,by simpa only [←ex] using repr.symm⟩)
     rw [abs_of_neg xn] at ex
     have hn:x= -b:=neg_eq_iff_eq_neg.mp ex
     exact Or.inl (Or.inr ⟨y,hy,by simpa only [←Complex.ofReal_neg,←hn] using repr.symm⟩)
 exact (measure_mono cover).trans_lt ((measure_union_lt_top (measure_union_lt_top
   (finite_sideLine _ _ _) (finite_sideLine _ _ _)) (measure_union_lt_top
   (finite_sideLine _ _ _) (finite_sideLine _ _ _))): (Measure.hausdorffMeasure 1) W<⊤)
#print axioms finite_open_frontier
end KiwiLean.R404.Triangular.PivotalTest
