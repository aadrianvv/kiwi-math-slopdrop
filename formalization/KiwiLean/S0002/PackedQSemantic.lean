import KiwiLean.S0002.PackedPhysicalFourier
import KiwiLean.S0002.PhysicalVariation
import KiwiLean.S0002.HomogeneousSquare
import KiwiLean.S0002.PackedFourierBoundsCheck
import Mathlib.Tactic.LinearCombination

/-! Read back the weighted exact q polynomial as the true physical second
variation at the stereographic frame. The final all-frames invariance and
unrestricted curve localization remain separate. -/
namespace KiwiLean.S0002.PackedQSemantic
open DensePolyCertificate DenseLaurent PackedFrameData PackedQPolynomial PackedPhysicalFourier
open PhysicalFourier Jacobi CircleLaurent LaurentPolynomial Complex StereographicFrame
open scoped BigOperators
noncomputable section

lemma coeff_F (p q : ℝ) (m : ℕ) :
  evalPair p q (coeffL Fnum m) = (M p q:ℂ)*(Fpoly (chartE p q) (chartG p q)).coeff m := by
  rw [←coeff_evalL,eval_Fnum]
  rw [←single_eq_C]
  simp only [AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add]
lemma coeff_A (p q : ℝ) (m : ℕ) :
  evalPair p q (coeffL Anum m) = (M p q:ℂ)*(Apoly (chartE p q) (chartG p q) (chartN p q)).coeff m := by
  rw [←coeff_evalL,eval_Anum]
  rw [←single_eq_C]
  simp only [AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add]

lemma amp_square (p q : ℝ) (z : ℂ) (a : Pair) (h : evalPair p q a=(M p q:ℂ)*z) :
    4*((evalPoly p q a.1)^2+(evalPoly p q a.2)^2)= (M p q)^2*Jacobi.normSq (2*z.re,-2*z.im) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [evalPair,Complex.mul_re,Complex.mul_im] at hre him
  rw [hre,him];unfold Jacobi.normSq;ring

lemma eval_qTerm_real (p q : ℝ) (m : ℕ) (hm : m∈Finset.Icc 3 24) :
    evalPoly p q (qTerm m) = (Laurent.W:ℝ)*(M p q)^2*
      (if m%2=0 then evenWeight m*Jacobi.normSq (amp (Fpoly (chartE p q) (chartG p q)) m)
       else oddWeight m*Jacobi.normSq (amp (Apoly (chartE p q) (chartG p q) (chartN p q)) m)) := by
  have hw:=Laurent.weight_exact m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  unfold qTerm selected
  simp only [evalPoly_scale,evalPoly_add,evalPoly_pow,Int.cast_mul,Int.cast_ofNat]
  by_cases he : m%2=0
  · simp only [he,ite_true] at hw ⊢
    have H := amp_square p q _ _ (coeff_F p q m)
    unfold amp
    rw [hw]
    linear_combination ((Laurent.W:ℝ)*evenWeight m)*H
  · simp only [he,ite_false] at hw ⊢
    have H := amp_square p q _ _ (coeff_A p q m)
    unfold amp
    rw [hw]
    linear_combination ((Laurent.W:ℝ)*oddWeight m)*H

lemma eval_Qacc_real (p q : ℝ) (ms : List ℕ) : evalPoly p q (Qacc ms)=(ms.map (fun m=> evalPoly p q (qTerm m))).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [Qacc,ih]

lemma eval_Qnum (p q : ℝ) : evalPoly p q Qnum=(Laurent.W:ℝ)*(M p q)^2*qStar (chartE p q) (chartG p q) (chartN p q) := by
  unfold Qnum qStar reduced used
  rw [eval_Qacc_real,←List.sum_toFinset _ (show modes.Nodup by decide),show modes.toFinset=Finset.Icc 3 24 by decide]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact eval_qTerm_real p q m hm


open HomogeneousBridge HomogeneousSquare HomogeneousCell

def realCsum (d r t : ℝ) : List Term→ℝ
  | [] => 0
  | (i,j,a)::ts => (a:ℝ)*24^(2*i+3*j)*(r^i*t^j*d^(48-4*i-6*j))+realCsum d r t ts

lemma eval_candidateAcc (p q : ℝ) (ts : List Term) :
  evalPoly p q (candidateAcc ts)=realCsum (evalPoly p q Dp) (evalPoly p q Rnormal) (evalPoly p q Tnormal) ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih => obtain ⟨i,j,a⟩:=a; simp [candidateAcc,realCsum,ih]

lemma realCsum_clear (d r t : ℝ) (ts : List Term) (h : valid ts = true) :
    realCsum d (2*d^4*r) (d^6*t) ts = d^48*(normalizedSum r t ts+((HomogeneousInput.denominator/6:ℤ):ℝ)) := by
  induction ts with
  | nil => simp [realCsum,normalizedSum]
  | cons a ts ih =>
    obtain ⟨i,j,a⟩:=a
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have Hexp : 4*i+6*j+(48-4*i-6*j)=48 := by omega
    have Hd : d^(4*i)*d^(6*j)*d^(48-4*i-6*j)=d^48 := by rw [←pow_add,←pow_add,Hexp]
    have H24 : (24:ℝ)^(2*i+3*j)=(576:ℝ)^i*(13824:ℝ)^j := by rw [pow_add,pow_mul,pow_mul];norm_num
    have H1152 : (2:ℝ)^i*(576:ℝ)^i=(1152:ℝ)^i := by rw [←mul_pow];norm_num
    simp only [realCsum,normalizedSum,ih h.2,H24,mul_pow,←pow_mul]
    calc
      _ = ((a:ℝ)*(2^i*576^i)*(13824^j)*r^i*t^j)*(d^(4*i)*d^(6*j)*d^(48-4*i-6*j))+
          d^48*(normalizedSum r t ts+((HomogeneousInput.denominator/6:ℤ):ℝ)) := by ring
      _ = _ := by rw [Hd,H1152];ring

lemma eval_Rnormal (p q : ℝ) : evalPoly p q Rnormal = 2*(D p q)^4*
    rad ((chartN p q 0)^2) ((chartN p q 1)^2) ((chartN p q 2)^2) := by
  have hd : D p q≠0 := (D_pos p q).ne'
  simp [Rnormal,eval_Np,chartN,divide,rad]
  field_simp [hd]
  ring
lemma eval_Tnormal (p q : ℝ) : evalPoly p q Tnormal = (D p q)^6*
    triple ((chartN p q 0)^2) ((chartN p q 1)^2) ((chartN p q 2)^2) := by
  have hd : D p q≠0 := (D_pos p q).ne'
  simp [Tnormal,eval_Np,chartN,divide,triple]
  field_simp [hd]

def chartR (p q : ℝ) := rad ((chartN p q 0)^2) ((chartN p q 1)^2) ((chartN p q 2)^2)
def chartT (p q : ℝ) := triple ((chartN p q 0)^2) ((chartN p q 1)^2) ((chartN p q 2)^2)

lemma eval_Cnum (p q : ℝ) : evalPoly p q Cnum = (D p q)^48*(HomogeneousInput.denominator:ℝ)*candidate (chartR p q) (chartT p q) := by
  unfold Cnum
  rw [eval_candidateAcc,eval_Dp,eval_Rnormal,eval_Tnormal,realCsum_clear _ _ _ _ terms_valid]
  unfold candidate chartR chartT
  have hd : (HomogeneousInput.denominator:ℝ)≠0 := by norm_num [HomogeneousInput.denominator]
  have he : (((HomogeneousInput.denominator/6:ℤ):ℝ))=(HomogeneousInput.denominator:ℝ)/6 := by norm_num [HomogeneousInput.denominator]
  rw [he]
  field_simp [hd]
  ring

lemma qStar_chart_eq_of_zero (p q : ℝ) (hzero : evalPoly p q difference=0) : qStar (chartE p q) (chartG p q) (chartN p q)=candidate (chartR p q) (chartT p q) := by
  have H := hzero
  simp only [difference,evalPoly_add,evalPoly_scale,Int.cast_neg,Int.cast_mul,Int.cast_pow,eval_Qnum,eval_Cnum] at H
  have hD : D p q≠0 := (D_pos p q).ne'
  have hN : (HomogeneousInput.denominator:ℝ)≠0 := by norm_num [HomogeneousInput.denominator]
  have hW : (Laurent.W:ℝ)≠0 := by norm_num [Laurent.W]
  have hM : (MC:ℝ)≠0 := by norm_num [MC]
  unfold M at H
  have H' : (HomogeneousInput.denominator:ℝ)*(Laurent.W:ℝ)*(MC:ℝ)^2*(D p q)^48*
      (qStar (chartE p q) (chartG p q) (chartN p q)-candidate (chartR p q) (chartT p q))=0 := by linear_combination H
  have hNZ : (HomogeneousInput.denominator:ℝ)*(Laurent.W:ℝ)*(MC:ℝ)^2*(D p q)^48 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hN hW) (pow_ne_zero _ hM)) (pow_ne_zero _ hD)
  exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_left hNZ)

/-- The arithmetic lower bound attached to the actual physical second
variation at the rational orthonormal chart (all non-south-pole normals). -/
theorem chart_qStar_ge_one_sixth_of_zero (p q : ℝ) (hzero : evalPoly p q difference=0) : 1/6≤qStar (chartE p q) (chartG p q) (chartN p q) := by
  rw [qStar_chart_eq_of_zero p q hzero]
  have h := (normalized_frame p q).1
  have H : (chartN p q 0)^2+(chartN p q 1)^2+(chartN p q 2)^2=1 := by
    change StereographicFrame.dot (chartN p q) (chartN p q)=1 at h
    unfold StereographicFrame.dot at h
    nlinarith [h]
  exact candidate_ge_one_sixth _ _ _ H

end
end KiwiLean.S0002.PackedQSemantic
