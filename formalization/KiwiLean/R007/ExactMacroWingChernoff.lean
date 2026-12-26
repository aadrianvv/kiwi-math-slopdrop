import KiwiLean.R007.ExactMacroLetterMGF
import KiwiLean.R007.ExactPairLateBridgePrice
import Mathlib.Probability.Moments.Basic
/-! Genuine ordinary fluctuations of a whole macroscopic Gibbs wing.
The weights may have either sign; the same estimate includes terminal counts,
masses divided by the last index, and any truncated partial window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set Finset Temperature
open scoped ENNReal

def lateLogRate (M:ℝ)(L i:ℕ):ℝ:=-(((L:ℝ)+(i:ℝ)+1)/M)
def lateObservable {w:ℕ}(M:ℝ)(L:ℕ)(v:Fin w→ℝ)(z:Fin w→ℕ):ℝ:=
  ∑i, v i*((z i:ℝ)-ell₁ 1 (lateLogRate M L i))

theorem late_wing_mgf {M a t:ℝ}(mp:0<M)(ap:0<a){L w:ℕ}
    (cut:a*M≤(L:ℝ)+1)(strip:|t|≤a/2)(v:Fin w→ℝ)(hv:∀i,|v i|≤1):
    let W:=tailWingLaw (boltzTilt M mp) L w
    let F:=lateObservable M L v
    Integrable (fun z=>exp (t*F z)) W ∧ mgf F W t≤exp ((w:ℝ)*macroVarianceCap a*t^2/2):=by
  intro W F
  let p:=fun i:Fin w=>geomSuccess (boltzTilt M mp) (L+i.val)
  let x:=fun i:Fin w=>lateLogRate M L i
  have P(i:Fin w):(p i:ℝ)=1-exp (x i):=by
    change 1-(exp (-1/M))^(L+i.val+1)=1-exp (-(((L:ℝ)+(i.val:ℝ)+1)/M))
    rw [←exp_nat_mul];push_cast;congr 2;ring
  have X(i:Fin w):x i≤ -a:=by
    change -(_/M)≤ -a
    apply neg_le_neg
    apply (le_div_iff₀ mp).mpr
    linarith only[cut,(Nat.cast_nonneg i.val:0≤(i.val:ℝ))]
  let g:=fun (i:Fin w)(n:ℕ)=>exp ((t*v i)*((n:ℝ)-ell₁ 1 (x i)))
  have S(i:Fin w):|t*v i|≤a/2:=by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv i)).trans strip
  have gpos(i:Fin w):0<∫n,g i n ∂geometricMeasure (p i):=by
    change 0<∫n:ℕ,exp ((t*v i)*((n:ℝ)-ell₁ 1 (x i))) ∂geometricMeasure (p i)
    rw [single_centered_geom_mgf (x:=x i) (t:=t*v i) (by linarith only[X i,ap])
      (by linarith only[X i,(abs_le.mp (S i)).2,ap]) (p i) (P i)]
    exact exp_pos _
  have gbd(i:Fin w):(∫n,g i n ∂geometricMeasure (p i))≤exp (macroVarianceCap a*t^2/2):=by
    apply (macro_letter_mgf ap (X i) (S i) _ (P i)).trans
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by unfold macroVarianceCap;positivity)
    have A:|t*v i|≤|t|:=by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (hv i)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) A 2
  have E:(fun z=>exp (t*F z))=fun z=>∏i,g i (z i):=by
    funext z;unfold F lateObservable g;rw [mul_sum,exp_sum]
    apply prod_congr rfl;intro i _;congr 1;ring
  have I:(∫z,exp (t*F z) ∂W)=∏i,∫n,g i n ∂geometricMeasure (p i):=by
    rw [E];exact integral_fintype_prod_eq_prod g
  refine ⟨Integrable.of_integral_ne_zero (ne_of_gt (I.symm ▸ prod_pos (fun i _=>gpos i))),?_⟩
  rw [mgf,I]
  calc
    _ ≤ ∏_i:Fin w,exp (macroVarianceCap a*t^2/2):=Finset.prod_le_prod₀ (fun i _=>(gpos i).le) (fun i _=>gbd i)
    _ = _:=by simp only [prod_const,card_univ,Fintype.card_fin,←exp_nat_mul];congr 1;ring

theorem late_two_tails {M a t:ℝ}(mp:0<M)(ap:0<a){L w:ℕ}
    (cut:a*M≤(L:ℝ)+1)(tp:0≤t)(strip:t≤a/2)(v:Fin w→ℝ)(hv:∀i,|v i|≤1)(u:ℝ):
    (tailWingLaw (boltzTilt M mp) L w).real {z|u≤|lateObservable M L v z|}≤
       2*exp ((w:ℝ)*macroVarianceCap a*t^2/2-t*u):=by
  let W:=tailWingLaw (boltzTilt M mp) L w
  let F:=lateObservable M L v
  obtain ⟨Ip,Bp⟩:=late_wing_mgf (t:=t) mp ap cut (by rwa [abs_of_nonneg tp]) v hv
  obtain ⟨In,Bn⟩:=late_wing_mgf (t:=-t) mp ap cut (by rw [abs_neg,abs_of_nonneg tp];exact strip) v hv
  have U:=measure_ge_le_exp_mul_mgf (X:=F) (μ:=W) u tp Ip
  have D:=measure_le_le_exp_mul_mgf (X:=F) (μ:=W) (-u) (neg_nonpos.mpr tp) In
  let bill:=exp ((w:ℝ)*macroVarianceCap a*t^2/2-t*u)
  have Up:W.real {z|u≤F z}≤bill:=by
    apply U.trans
    unfold bill
    rw [exp_sub,div_eq_inv_mul,←exp_neg,←neg_mul]
    exact mul_le_mul_of_nonneg_left Bp (exp_pos _).le
  have Dn:W.real {z|F z≤ -u}≤bill:=by
    simp only [neg_neg,mul_neg,neg_sq] at D Bn
    apply D.trans
    unfold bill;rw [exp_sub,div_eq_inv_mul,←exp_neg]
    exact mul_le_mul_of_nonneg_left Bn (exp_pos _).le
  have S:{z|u≤|F z|}⊆ {z|u≤F z}∪{z|F z≤ -u}:=by
    intro z h;change u≤|F z| at h
    rcases le_total 0 (F z) with pos|neg
    · exact Or.inl (by rwa [abs_of_nonneg pos] at h)
    · right;change F z≤ -u;rw [abs_of_nonpos neg] at h;linarith only[h]
  exact (measureReal_mono (μ:=W) S).trans ((measureReal_union_le ..).trans (by linarith only[Up,Dn]))

#print axioms late_wing_mgf
#print axioms late_two_tails
end KiwiLean.R007.BlockFourier.MacroBridge
