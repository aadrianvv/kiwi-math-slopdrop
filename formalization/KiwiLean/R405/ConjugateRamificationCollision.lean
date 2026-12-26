import KiwiLean.R405.RationalSphereCharts
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Ring.Finite

/-! # A conjugate pair of full ramification points gives a concrete real collision
No topological degree or classification of exceptional rational maps is
imported. An explicit real input different from infinity has precisely the
same image as infinity, by evaluating the two genuine homogeneous fibers. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial Complex
open scoped OnePoint Polynomial ComplexConjugate
noncomputable section

theorem full_root_polynomial (P:ℂ[X]) (a:ℂ) (n:ℕ) (nz:P≠0) (deg:P.natDegree≤n)
    (ord:P.rootMultiplicity a=n) : P=C (P.coeff n)*(X-C a)^n := by
  let M:ℂ[X]:=(X-C a)^n
  have mon:M.Monic:=(monic_X_sub_C a).pow n
  have dm:M.natDegree=n:=by simp [M,natDegree_pow]
  have hdvd : (X-C a)^n ∣ P := by rw [←ord]; exact P.pow_rootMultiplicity_dvd a
  obtain ⟨R,fac⟩ : M∣P := hdvd
  have rn:R≠0:=by rintro rfl;exact nz (by simpa using fac)
  have dn:P.natDegree=M.natDegree+R.natDegree:=by rw [fac,natDegree_mul mon.ne_zero rn]
  have dr:R.natDegree=0:=by omega
  have rc:R=C (R.coeff 0):=eq_C_of_natDegree_eq_zero dr
  have eq:P=M*C (R.coeff 0):=fac.trans (congrArg (M*·) rc)
  have lead:P.coeff n=R.coeff 0:=by rw [eq,coeff_mul_C,←dm,mon.coeff_natDegree,one_mul]
  rw [lead,mul_comm];exact eq

/-- Among finite real parameters, exhibit a genuine second point whose
two normalized tangent-independent fiber powers have the same value. -/
theorem real_root_power_collision (n:ℕ) (hn:2≤n) (a:ℂ) (na:conj a≠a) :
    ∃z:ℂ,conj z=z ∧ z≠conj a ∧ (z-a)^n=(z-conj a)^n := by
  let w:=Complex.exp (2*(Real.pi:ℂ)*I/(n:ℂ))
  have prim:IsPrimitiveRoot w n:=Complex.isPrimitiveRoot_exp n (by omega)
  have nw:w≠1:=prim.ne_one (by omega)
  have n0:w≠0:=by intro he;have h:=prim.pow_eq_one;rw [he,zero_pow (show n≠0 by omega)] at h;exact zero_ne_one h
  have order:IsOfFinOrder w:=isOfFinOrder_iff_pow_eq_one.mpr ⟨n,by omega,prim.pow_eq_one⟩
  have cw:conj w=w⁻¹:=(Complex.inv_eq_conj order.norm_eq_one).symm
  let z:=(a-w*conj a)/(1-w)
  have den:(1:ℂ)-w≠0:=sub_ne_zero.mpr nw.symm
  have ez:z-a=w*(z-conj a):=by dsimp [z];field_simp [den];ring
  have e':conj z-conj a=w⁻¹*(conj z-a):=by
    simpa only [map_sub,map_mul,conj_conj,cw] using congrArg conj ez
  have e2:(conj z)-a=w*(conj z-conj a):=by rw [e',←mul_assoc,mul_inv_cancel₀ n0,one_mul]
  have fixed:conj z=z:=by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (conj z-z)*(1-w)=0 from by linear_combination e2-ez)).resolve_right den
  have ne:z≠conj a:=by
    intro he
    have :=ez
    rw [he,sub_self,mul_zero] at this
    exact na (sub_eq_zero.mp this)
  exact ⟨z,fixed,ne,by rw [ez,mul_pow,prim.pow_eq_one,one_mul]⟩

/-- The two genuine finite-value fibers having full multiplicity at conjugate
points make the real-line restriction noninjective. Identifying the fibers
uses no prior Möbius or monomial conjugacy. -/
theorem full_conjugate_fibers_collide (n:ℕ) (hn:2≤n) (P Q:ℂ[X])
    (pn:P.natDegree≤n) (qn:Q.natDegree≤n) (nonc:∀c:ℂ,P≠C c*Q)
    (a u v:ℂ) (na:conj a≠a) (uv:u≠v)
    (ord1:(P-C u*Q).rootMultiplicity a=n)
    (ord2:(P-C v*Q).rootMultiplicity (conj a)=n) :
    ∃z:ℂ,conj z=z ∧ sphereRational n P Q (z:OnePoint ℂ)=sphereRational n P Q ∞ := by
  obtain ⟨z,realz,ne,pows⟩:=real_root_power_collision n hn a na
  let W:=(z-conj a)^n
  have Wne:W≠0:=pow_ne_zero _ (sub_ne_zero.mpr ne)
  have deg (c:ℂ):(P-C c*Q).natDegree≤n:=le_trans (natDegree_sub_le ..)
    (max_le pn ((natDegree_C_mul_le ..).trans qn))
  have eval1:=congrArg (Polynomial.eval z) (full_root_polynomial _ a n (sub_ne_zero.mpr (nonc u)) (deg u) ord1)
  have eval2:=congrArg (Polynomial.eval z) (full_root_polynomial _ (conj a) n (sub_ne_zero.mpr (nonc v)) (deg v) ord2)
  have l:P.eval z-u*Q.eval z=(P.coeff n-u*Q.coeff n)*W:=by
    simpa only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,coeff_sub,coeff_C_mul,pows,W] using eval1
  have r:P.eval z-v*Q.eval z=(P.coeff n-v*Q.coeff n)*W:=by
    simpa only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,coeff_sub,coeff_C_mul,W] using eval2
  have q:Q.eval z=Q.coeff n*W:=by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (u-v)*(Q.eval z-Q.coeff n*W)=0 from by linear_combination r-l)).resolve_left (sub_ne_zero.mpr uv)
  have p:P.eval z=P.coeff n*W:=by linear_combination l+u*q
  refine ⟨z,realz,?_⟩
  change projectiveValue (P.eval z) (Q.eval z)=projectiveValue (P.coeff n) (Q.coeff n)
  rw [p,q,projectiveValue_scale Wne]

#print axioms full_root_polynomial
#print axioms real_root_power_collision
#print axioms full_conjugate_fibers_collide
end
end KiwiLean.R405
