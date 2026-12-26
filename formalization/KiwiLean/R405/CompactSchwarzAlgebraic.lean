import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.DiscreteSubset

/-! # Compact Schwarz algebraicity, from the actual spherical reads
A consolidated native certificate; the component headings locate the ingredients. -/

/-! # Compact germ surfaces have no nonconstant holomorphic functions
Only the local, open complex parameter maps are used, so even the original
branched parameters can serve as the full set of charts for this theorem. -/
namespace KiwiLean.R405.CompactCertificate
open Set Filter Function Topology

theorem compact_complex_reads_constant {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] {H : X → ℂ}
    (h : ∀ x, ∃ p : ℂ → X, p 0=x ∧ Filter.map p (𝓝 0)=𝓝 x ∧ AnalyticAt ℂ (H ∘ p) 0) :
    ∃ c : ℂ, ∀ x, H x=c := by
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨p,hp,ho,ha⟩ := h x
    change Filter.map H (𝓝 x) ≤ 𝓝 (H x)
    rw [← ho,Filter.map_map,← hp]
    exact ha.continuousAt
  obtain ⟨m,_,hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set X).Nonempty)
    hc.norm.continuousOn
  let V := {z | H z=H m}
  have hclosed : IsClosed V := isClosed_eq hc continuous_const
  have hopen : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨p,hp,ho,ha⟩ := h x
    have Hmax : IsLocalMax (norm ∘ (H ∘ p)) (0:ℂ) := by
      apply Filter.Eventually.of_forall
      intro z
      change ‖H (p z)‖ ≤ ‖H (p 0)‖
      rw [hp,show H x=H m from hx]
      exact hmax (mem_univ (p z))
    rw [← ho]
    apply (Complex.eventually_eq_of_isLocalMax_norm
      (ha.eventually_analyticAt.mono fun _ hw => hw.differentiableAt) Hmax).mono
    intro w hw
    change H (p w)=H m
    exact hw.trans (by change H (p 0)=H m; rw [hp]; exact hx)
  have he := (show IsClopen V from ⟨hclosed,hopen⟩).eq_univ ⟨m,rfl⟩
  exact ⟨H m,fun x => show x∈V from he ▸ mem_univ x⟩

#print axioms compact_complex_reads_constant
end KiwiLean.R405.CompactCertificate



/-! # Finite principal parts without Riemann--Roch
Each analytic Taylor numerator has an explicit polynomial jet with analytic
remainder, allowing cancellation of all pole coefficients by ordinary finite
linear algebra. No general theorem about compact Riemann surfaces is imported. -/
namespace KiwiLean.R405.CompactCertificate
open Set Filter Function Topology
open scoped BigOperators

theorem finite_taylor_read (D : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (a : Fin D → ℂ) (t : ℂ → ℂ), AnalyticAt ℂ t 0 ∧
      ∀ z, f z= (∑ k : Fin D, a k*z^(k:ℕ)) + z^D*t z := by
  induction D generalizing f with
  | zero => exact ⟨fun _ => 0,f,hf,by simp⟩
  | succ D ih =>
    obtain ⟨_,hp⟩ := hf
    obtain ⟨a,t,ht,H⟩ := ih hp.has_fpower_series_dslope_fslope.analyticAt
    refine ⟨Fin.cons (f 0) a,t,ht,?_⟩
    intro z
    have Hs := sub_smul_dslope f (0:ℂ) z
    simp only [sub_zero,smul_eq_mul] at Hs
    rw [H z] at Hs
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ]
    have hsum : (∑ i : Fin D, a i*(z^(i:ℕ)*z))=(∑ i : Fin D, a i*z^(i:ℕ))*z := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum]
    linear_combination Hs.symm

/-- At each of q possible poles we keep the D principal coefficients plus the
constant coefficient. If there are more columns than observations, one and the
same nonzero relation kills every coefficient simultaneously. -/
theorem finite_jet_kernel {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℂ) (hdim : Fintype.card J < Fintype.card I) :
    ∃ c : I → ℂ, (∃ i, c i ≠ 0) ∧ ∀ j, (∑ i, c i*M i j)=0 := by
  classical
  have hn : ¬ LinearIndependent ℂ M := by
    intro hi
    have h := hi.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨c,hc,i,hi⟩ := hn
  refine ⟨c,⟨i,hi⟩,fun j => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc j

/-- Enough filtered monomials even with an ordinary-value constraint at every
pole. A fixed dummy marked point can be included among the q points. -/
theorem many_pole_monomials (q d : ℕ) :
    ∃ N : ℕ, q*(2*d*N+1) < (N+1)*(N+1) := by
  refine ⟨q*(2*d+1)+1,?_⟩
  nlinarith [Nat.zero_le (q^2*d), Nat.zero_le (q^2), Nat.zero_le (q*d)]

#print axioms finite_taylor_read
#print axioms finite_jet_kernel
end KiwiLean.R405.CompactCertificate



/-! # Actual common numerator and simultaneous pole cancellation for two coordinates
No branching or covering of the first map is needed, and the argument works in
every genus. Neither of the two coordinates needs to be finite at the poles. -/
namespace KiwiLean.R405.CompactCertificate
open Set Filter Function Topology
open scoped BigOperators

theorem lift_regularizer {f : ℂ → ℂ} {n d : ℕ} (h : AnalyticAt ℂ (fun z => z^n*f z) 0)
    (hn : n≤d) : AnalyticAt ℂ (fun z => z^d*f z) 0 := by
  have H := (analyticAt_id.pow (d-n)).fun_mul h
  convert H using 1
  funext z
  change z^d*f z=z^(d-n)*(z^n*f z)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hn]

theorem common_pole_read {q : ℕ} (f g : Fin q → ℂ → ℂ)
    (hf : ∀ i, MeromorphicAt (f i) 0) (hg : ∀ i, MeromorphicAt (g i) 0) :
    ∃ d : ℕ, ∀ i, AnalyticAt ℂ (fun z => z^d*f i z) 0 ∧ AnalyticAt ℂ (fun z => z^d*g i z) 0 := by
  classical
  choose n hn using hf
  choose m hm using hg
  let d := Finset.univ.sup (fun i => max (n i) (m i))
  refine ⟨d,fun i => ?_⟩
  have hb : max (n i) (m i) ≤ d := by
    exact Finset.le_sup (f:=fun a:Fin q => max (n a) (m a)) (Finset.mem_univ i)
  exact ⟨lift_regularizer (by simpa only [sub_zero,smul_eq_mul] using hn i) ((le_max_left ..).trans hb),
    lift_regularizer (by simpa only [sub_zero,smul_eq_mul] using hm i) ((le_max_right ..).trans hb)⟩

/-- All (N+1)^2 actual mixed monomials have an analytic numerator after the
*same* D=2dN power, even where individual coordinates have different pole orders. -/
theorem regularized_mixed_read {f g : ℂ → ℂ} {d N : ℕ} (i j : Fin (N+1))
    (hf : AnalyticAt ℂ (fun z => z^d*f z) 0) (hg : AnalyticAt ℂ (fun z => z^d*g z) 0) :
    AnalyticAt ℂ (fun z : ℂ => z^(2*d*N)*(f z^(i:ℕ)*g z^(j:ℕ))) 0 := by
  let D := 2*d*N
  have hb : d*(i:ℕ)+d*(j:ℕ)≤D := by
    change d*(i:ℕ)+d*(j:ℕ)≤2*d*N
    have H := Nat.mul_le_mul_left d (show (i:ℕ)+(j:ℕ)≤N+N from Nat.add_le_add (by omega) (by omega))
    simpa [Nat.mul_add,two_mul,Nat.add_mul] using H
  have HX := (analyticAt_id.pow (D-(d*i+d*j))).fun_mul ((hf.pow (i:ℕ)).fun_mul (hg.pow (j:ℕ)))
  convert HX using 1
  funext z
  change z^D*(f z^(i:ℕ)*g z^(j:ℕ))=z^(D-(d*i+d*j))*((z^d*f z)^(i:ℕ)*(z^d*g z)^(j:ℕ))
  simp only [mul_pow,← pow_mul]
  rw [show z^D=z^(D-(d*i+d*j))*(z^(d*i)*z^(d*j)) from by rw [← pow_add,← pow_add,Nat.sub_add_cancel hb]]
  ring

/-- Cancellations in the numerator produce an analytic function vanishing at
the puncture after dividing by z^D. The relation is quantitative in the precise
jet order D, not a purported general compact-surface theorem. -/
theorem remove_mixed_principal_part {I : Type*} [Fintype I] (D : ℕ)
    (F : I → ℂ → ℂ) (c : I → ℂ) (a : I → Fin (D+1) → ℂ) (t : I → ℂ → ℂ)
    (ht : ∀ i, AnalyticAt ℂ (t i) 0)
    (H : ∀ i z, z^D*F i z= (∑ k:Fin (D+1),a i k*z^(k:ℕ)) + z^(D+1)*t i z)
    (hc : ∀ k, (∑ i, c i * a i k)=0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ L 0=0 ∧
      ∀ z, z≠0 → (∑ i, c i * F i z)=L z := by
  classical
  let Ht (z:ℂ) := ∑ i, c i*t i z
  let L (z:ℂ) := z*Ht z
  have Hat : AnalyticAt ℂ Ht 0 := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.fun_mul (ht i)
  refine ⟨L,analyticAt_id.fun_mul Hat,zero_mul _,?_⟩
  intro z hz
  have hsum : (∑ i, c i*(∑ k:Fin (D+1),a i k*z^(k:ℕ)))=0 := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.sum_mul,hc,zero_mul]
  apply mul_left_cancel₀ (pow_ne_zero D hz)
  calc
    _ = ∑ i, c i*(z^D*F i z) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ = (∑ i, c i*(∑ k:Fin (D+1),a i k*z^(k:ℕ))) + ∑ i, c i*(z^(D+1)*t i z) := by
      simp only [H,mul_add,Finset.sum_add_distrib]
    _ = z^D*L z := by
      rw [hsum,zero_add]
      dsimp only [L,Ht]
      rw [← mul_assoc,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring

#print axioms common_pole_read
#print axioms regularized_mixed_read
#print axioms remove_mixed_principal_part
end KiwiLean.R405.CompactCertificate



/-! # Algebraic dependence of the two physical meromorphic coordinates
A finite marked set contains the actual poles and one ordinary point if
necessary. Local meromorphy fixes a uniform pole bound. Finite jet counting
constructs one global, nonzero bivariate polynomial and forces its vanishing
at every finite point off the marked set, in every genus. No general theorem
on algebraic compact Riemann surfaces or Riemann--Roch is assumed. -/
namespace KiwiLean.R405.CompactCertificate
open Set Filter Function Topology
open scoped BigOperators

theorem compact_meromorphic_pair_relation {X : Type*} [TopologicalSpace X] [T1Space X]
    [CompactSpace X] [ConnectedSpace X] (q : ℕ) (mark : Fin (q+1) → X)
    (F G : X → ℂ) (chart : X → ℂ → X) (origin : ∀ x, chart x 0=x)
    (hop : ∀ x, Filter.map (chart x) (𝓝 0)=𝓝 x)
    (hs : ∀ x, x∉range mark → AnalyticAt ℂ (F ∘ chart x) 0 ∧ AnalyticAt ℂ (G ∘ chart x) 0)
    (hMF : ∀ i, MeromorphicAt (F ∘ chart (mark i)) 0)
    (hMG : ∀ i, MeromorphicAt (G ∘ chart (mark i)) 0)
    (hpun : ∀ i, ∀ᶠ z in 𝓝[≠] (0:ℂ), chart (mark i) z∉range mark) :
    ∃ (N : ℕ) (c : Fin (N+1) × Fin (N+1) → ℂ), (∃ i, c i ≠ 0) ∧
      ∀ x, x∉range mark → (∑ i, c i*(F x^(i.1:ℕ)*G x^(i.2:ℕ)))=0 := by
  classical
  obtain ⟨d,hD⟩ := common_pole_read (fun i => F ∘ chart (mark i))
    (fun i => G ∘ chart (mark i)) hMF hMG
  obtain ⟨N,hN⟩ := many_pole_monomials (q+1) d
  let I := Fin (N+1) × Fin (N+1)
  let D := 2*d*N
  let W (i:I) (x:X) := F x^(i.1:ℕ)*G x^(i.2:ℕ)
  have han (i:I) (p:Fin (q+1)) :
      AnalyticAt ℂ (fun z : ℂ => z^D*W i (chart (mark p) z)) 0 :=
    regularized_mixed_read i.1 i.2 (hD p).1 (hD p).2
  choose a t ht hrep using fun (i:I) (p:Fin (q+1)) => finite_taylor_read (D+1) (han i p)
  let M (i:I) (j:Fin (q+1) × Fin (D+1)) := a i j.1 j.2
  have hdim : Fintype.card (Fin (q+1) × Fin (D+1)) < Fintype.card I := by
    simpa [I,D] using hN
  obtain ⟨c,hc,hobs⟩ := finite_jet_kernel M hdim
  let S (x:X) := ∑ i:I, c i*W i x
  let H (x:X) := if x∈range mark then (0:ℂ) else S x
  have hclosed : IsClosed (range mark) := (finite_range mark).isClosed
  have hreg (x:X) : AnalyticAt ℂ (H ∘ chart x) 0 := by
    by_cases hx : x∈range mark
    · obtain ⟨p,rfl⟩ := hx
      obtain ⟨L,hL,hL0,hval⟩ := remove_mixed_principal_part D
        (fun i z => W i (chart (mark p) z)) c (fun i => a i p) (fun i => t i p)
        (fun i => ht i p) (fun i z => hrep i p z) (fun k => hobs (p,k))
      apply hL.congr
      apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
      · filter_upwards [hpun p,self_mem_nhdsWithin] with z hz hz0
        change L z=H (chart (mark p) z)
        rw [show H (chart (mark p) z)=S (chart (mark p) z) from ite_eq_right hz]
        exact (hval z hz0).symm
      · simp [H,origin,hL0]
    · have hN : ∀ᶠ z in 𝓝 (0:ℂ), chart x z∉range mark := by
        have hpre : (range mark)ᶜ ∈ Filter.map (chart x) (𝓝 0) :=
          hop x ▸ hclosed.isOpen_compl.mem_nhds hx
        exact hpre
      have hA : AnalyticAt ℂ (S ∘ chart x) 0 := by
        change AnalyticAt ℂ (fun z => ∑ i:I, c i*(F (chart x z)^(i.1:ℕ)*G (chart x z)^(i.2:ℕ))) 0
        apply Finset.analyticAt_fun_sum
        intro i _
        exact analyticAt_const.fun_mul (((hs x hx).1.pow _).fun_mul ((hs x hx).2.pow _))
      exact hA.congr (hN.mono fun z hz => (ite_eq_right hz).symm)
  obtain ⟨k,hk⟩ := compact_complex_reads_constant (H:=H) (fun x => ⟨chart x,origin x,hop x,hreg x⟩)
  have hk0 : k=0 := by simpa [H] using (hk (mark 0)).symm
  refine ⟨N,c,hc,fun x hx => ?_⟩
  have he : H x=S x := ite_eq_right hx
  exact he.symm.trans ((hk x).trans hk0)

#print axioms compact_meromorphic_pair_relation
end KiwiLean.R405.CompactCertificate



/-! # A genuine real algebraic equation for the physical Schwarz trace
A polynomial in independent complex coordinates cannot disappear under the
invertible substitution (x+iy,x-iy). Multiplication by its coefficientwise
conjugate produces an actual nonzero polynomial in ℝ[X,Y], not just a complex
formal relation called real by convention. -/
namespace KiwiLean.R405.CompactCertificate
open Set Function Complex
open scoped BigOperators ComplexConjugate Polynomial
noncomputable section

private theorem finite_power_independence {n : ℕ} (a : Fin n → ℂ)
    (h : ∀ z : ℂ, (∑ i, a i*z^(i:ℕ))=0) : ∀ i, a i=0 := by
  classical
  let p : Polynomial ℂ := ∑ i, Polynomial.C (a i)*Polynomial.X^(i:ℕ)
  have he : p=0 := Polynomial.funext fun z => by simpa [p,Polynomial.eval_finsetSum] using h z
  intro i
  have H := congrArg (fun P : Polynomial ℂ => P.coeff (i:ℕ)) he
  have htest (j:Fin n) : ((i:ℕ)=(j:ℕ)) ↔ i=j := Fin.val_injective.eq_iff
  simpa [p,Polynomial.coeff_C_mul_X_pow,htest] using H

private theorem nonzero_mixed_coordinates {n : ℕ} (a : Fin n × Fin n → ℂ) (ha : ∃ i, a i≠0) :
    ∃ z w : ℂ, (∑ i, a i*(z^(i.1:ℕ)*w^(i.2:ℕ)))≠0 := by
  classical
  by_contra! h
  have hrow (w:ℂ) : ∀ i : Fin n, (∑ j : Fin n, a (i,j)*w^(j:ℕ))=0 := by
    apply finite_power_independence
    intro z
    rw [← h z w,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨⟨i,j⟩,hne⟩ := ha
  exact hne (finite_power_independence (fun j => a (i,j)) (fun w => hrow w i) j)

private def cartPoly {n : ℕ} (a : Fin n × Fin n → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ i, MvPolynomial.C (a i) *
    ((MvPolynomial.X 0 + MvPolynomial.C I * MvPolynomial.X 1)^(i.1:ℕ) *
     (MvPolynomial.X 0 - MvPolynomial.C I * MvPolynomial.X 1)^(i.2:ℕ))

private theorem cartPoly_eval {n : ℕ} (a : Fin n × Fin n → ℂ) (s : Fin 2 → ℂ) :
    MvPolynomial.eval s (cartPoly a)=
      ∑ i, a i*((s 0+I*s 1)^(i.1:ℕ)*(s 0-I*s 1)^(i.2:ℕ)) := by
  simp [cartPoly]

private theorem cartPoly_ne_zero {n : ℕ} (a : Fin n × Fin n → ℂ) (ha : ∃ i, a i≠0) :
    cartPoly a≠0 := by
  obtain ⟨z,w,hzw⟩ := nonzero_mixed_coordinates a ha
  let s : Fin 2 → ℂ := ![(z+w)/2,(z-w)/(2*I)]
  have hs : s 0 + I*s 1=z ∧ s 0-I*s 1=w := by
    dsimp [s]
    constructor <;> field_simp <;> ring
  intro H
  have he := cartPoly_eval a s
  rw [H,map_zero,hs.1,hs.2] at he
  exact hzw he.symm

/-- Descend a complex Cartesian polynomial's zero set on the real plane. -/
theorem real_polynomial_vanishing {T : Set ℂ} {n : ℕ} (a : Fin n × Fin n → ℂ)
    (ha : ∃ i, a i≠0) (hT : ∀ z∈T, (∑ i, a i*(z^(i.1:ℕ)*(conj z)^(i.2:ℕ)))=0) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p≠0 ∧
      ∀ z∈T, MvPolynomial.eval ![z.re,z.im] p=0 := by
  classical
  let P := cartPoly a
  let k : ℂ →+* ℂ := starRingEnd ℂ
  let c : ℝ →+* ℂ := Complex.ofRealHom
  have hv : LeftInverse k k := fun z => Complex.conj_conj z
  let s : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ := MvPolynomial.map k
  have hs : LeftInverse s s := MvPolynomial.map_leftInverse hv
  let H := P*s P
  have hH : s H=H := by
    change s (P*s P)=P*s P
    rw [map_mul,hs P,mul_comm]
  have hH0 : H≠0 := mul_ne_zero (cartPoly_ne_zero a ha)
    (fun h => cartPoly_ne_zero a ha (hs.injective (h.trans (map_zero s).symm)))
  let R : MvPolynomial (Fin 2) ℝ := .ofCoeff ((AddMonoidAlgebra.coeff H).mapRange Complex.re (by simp))
  have hr : MvPolynomial.map c R = H := by
    apply (MvPolynomial.map_mapRange_eq_iff c Complex.re (by simp) H).2
    intro m
    apply Complex.conj_eq_iff_re.mp
    have E := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff m) hH
    simpa [s,k,MvPolynomial.coeff_map] using E
  refine ⟨R,fun h => hH0 (hr.symm.trans (h ▸ map_zero _)),?_⟩
  intro z hz
  let v : Fin 2 → ℝ := ![z.re,z.im]
  have hx : (c ∘ v) 0 + I*(c ∘ v) 1=z := by
    simpa [v,c,mul_comm] using Complex.re_add_im z
  have hy : (c ∘ v) 0 - I*(c ∘ v) 1=conj z := by
    simpa [v,c,mul_comm,sub_eq_add_neg] using congrArg conj (Complex.re_add_im z)
  have hp : MvPolynomial.eval (c ∘ v) P=0 := by
    have he := cartPoly_eval a (c ∘ v)
    rwa [hx,hy,hT z hz] at he
  apply Complex.ofReal_injective
  change c (MvPolynomial.eval v R)=0
  rw [MvPolynomial.map_eval,hr]
  simp [H,hp]

#print axioms real_polynomial_vanishing
end
end KiwiLean.R405.CompactCertificate



/-! # Finite spherical poles of the actual coordinate reads
At a pole the target coordinate is a reciprocal analytic germ, not a fictional
finite holomorphic function. The forward parameter may be branched; only local
openness at its center and isolated return to that center are used. -/
namespace KiwiLean.R405.CompactCertificate
open Set Filter Function Topology Complex
open scoped OnePoint ComplexConjugate BigOperators
noncomputable section

def affineRead (z : OnePoint ℂ) : ℂ := z.elim 0 id
def reciprocalRead (v : ℂ) : OnePoint ℂ := if v=0 then ∞ else ↑v⁻¹

@[simp] theorem affineRead_coe (z : ℂ) : affineRead (z : OnePoint ℂ)=z := rfl
@[simp] theorem affineRead_reciprocal (z : ℂ) : affineRead (reciprocalRead z)=z⁻¹ := by
  by_cases hz : z=0 <;> simp [reciprocalRead,hz,affineRead]
@[simp] theorem reciprocalRead_eq_pole (z : ℂ) : reciprocalRead z=∞ ↔ z=0 := by
  by_cases hz : z=0 <;> simp [reciprocalRead,hz]

/-- Concrete ordinary and reciprocal target-chart descriptions. -/
def SphereHolRead (F : ℂ → OnePoint ℂ) : Prop :=
  (F 0≠∞ → AnalyticAt ℂ (affineRead ∘ F) 0) ∧
  (F 0=∞ → ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ F =ᶠ[𝓝 0] reciprocalRead ∘ u)

theorem SphereHolRead.meromorphic {F : ℂ → OnePoint ℂ} (h : SphereHolRead F) :
    MeromorphicAt (affineRead ∘ F) 0 := by
  by_cases hz : F 0=∞
  · obtain ⟨u,hu,he⟩ := h.2 hz
    apply hu.meromorphicAt.inv.congr
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
    simp [hz]
  · exact (h.1 hz).meromorphicAt

theorem SphereHolRead.isolated_pole {F : ℂ → OnePoint ℂ} (h : SphereHolRead F)
    (hz : F 0=∞) (hn : ¬ (∀ᶠ z in 𝓝 (0:ℂ), F z=∞)) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), F z≠∞ := by
  obtain ⟨u,hu,he⟩ := h.2 hz
  rcases hu.eventually_eq_zero_or_eventually_ne_zero with H|H
  · exfalso; apply hn
    filter_upwards [he,H] with z hz hz'
    simpa [hz',reciprocalRead] using hz
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds,H] with z hz hne
    simpa [hz] using hne

theorem finite_spherical_poles {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → OnePoint ℂ) (hc : Continuous F)
    (chart : X → ℂ → X) (h0 : ∀ x, chart x 0=x)
    (ho : ∀ x, Filter.map (chart x) (𝓝 0)=𝓝 x)
    (h : ∀ x, SphereHolRead (F ∘ chart x))
    (hn : ∀ x, F x=∞ → ¬ (∀ᶠ z in 𝓝 (0:ℂ), F (chart x z)=∞)) :
    (F ⁻¹' {∞}).Finite := by
  let S := F ⁻¹' {∞}
  have hclosed : IsClosed S := isClosed_singleton.preimage hc
  apply hclosed.isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have H := (h x).isolated_pole (by change F (chart x 0)=∞; rw [h0]; exact hx) (hn x hx)
  have he : ∀ᶠ y in 𝓝 x, y∈S → y=x := by
    rw [← ho x]
    change ∀ᶠ z in 𝓝 (0:ℂ), chart x z∈S → chart x z=x
    rw [← nhdsNE_sup_pure (0:ℂ),Filter.eventually_sup]
    exact ⟨H.mono (fun _ hz hmem => False.elim (hz hmem)), by simp [h0]⟩
  obtain ⟨U,hU,hopen,hxin⟩ := mem_nhds_iff.mp he
  refine ⟨U,hopen,Subset.antisymm ?_ ?_⟩
  · exact fun y hy => hU hy.1 hy.2
  · exact singleton_subset_iff.mpr ⟨hxin,hx⟩

/-- An isolated-return complex parameter avoids every other point of a finite
set, with one and the same punctured neighborhood for the entire set. -/
theorem finite_mark_avoidance {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hS : S.Finite) {x : X} {p : ℂ → X}
    (ho : Filter.map p (𝓝 0)=𝓝 x) (hir : ∀ᶠ z in 𝓝[≠] (0:ℂ), p z≠x) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), p z∉S := by
  have hcl := (hS.sdiff (t:={x})).isClosed
  have he : ∀ᶠ z in 𝓝 (0:ℂ), p z∉S \ {x} := by
    change (S \ {x})ᶜ ∈ Filter.map p (𝓝 0)
    rw [ho]
    exact hcl.isOpen_compl.mem_nhds (by simp)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hir] with z hz heq
  exact fun h => hz ⟨h,heq⟩

theorem finite_mark_list {X : Type*} {S : Set X} (hs : S.Finite) (hn : S.Nonempty) :
    ∃ (q : ℕ) (mark : Fin (q+1) → X), range mark=S := by
  classical
  let : Fintype S := hs.fintype
  have hpos : 0<Fintype.card S := Fintype.card_pos_iff.mpr (nonempty_subtype.mpr hn)
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e : Fin (q+1) ≃ S := (finCongr hq.symm).trans (Fintype.equivFin S).symm
  refine ⟨q,fun i => (e i).val,?_⟩
  ext x
  exact ⟨by rintro ⟨i,rfl⟩; exact (e i).2,fun hx => ⟨e.symm ⟨x,hx⟩,by simp⟩⟩

#print axioms finite_spherical_poles
#print axioms finite_mark_avoidance
end
end KiwiLean.R405.CompactCertificate



/-! # A single finite value rules out all locally constant poles
The local spherical chart may be reciprocal and the source parameter may be
branched. Isolated zeros in the reciprocal chart imply that the interior of
the pole set is clopen. This eliminates any pointwise nondegeneracy hypothesis
from the compact algebraic-dependence theorem. -/
namespace KiwiLean.R405.CompactCertificate
open Set Filter Function Topology Complex
open scoped OnePoint

theorem no_open_pole_from_finite_value {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (F : X → OnePoint ℂ) (hc : Continuous F)
    (chart : X → ℂ → X) (h0 : ∀ x, chart x 0=x)
    (ho : ∀ x, Filter.map (chart x) (𝓝 0)=𝓝 x)
    (h : ∀ x, SphereHolRead (F ∘ chart x)) (hfinite : ∃ a,F a≠∞) :
    ∀ x, ¬ (∀ᶠ z in 𝓝 (0:ℂ), F (chart x z)=∞) := by
  let S := F ⁻¹' ({∞}:Set (OnePoint ℂ))
  have hs : IsClosed S := isClosed_singleton.preimage hc
  have he (x:X) : x∈interior S ↔ ∀ᶠ z in 𝓝 (0:ℂ), F (chart x z)=∞ := by
    rw [mem_interior_iff_mem_nhds,← ho x]
    rfl
  have hclosed : IsClosed (interior S) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    by_cases hz : x∈S
    · have hnot := (not_congr (he x)).mp hx
      have hp := (h x).isolated_pole (by change F (chart x 0)=∞; rw [h0]; exact hz) hnot
      rw [←ho x]
      change ∀ᶠ z in 𝓝 (0:ℂ), chart x z∉interior S
      rw [←nhdsNE_sup_pure (0:ℂ)]
      rw [Filter.eventually_sup]
      refine ⟨?_,by rw [Filter.eventually_pure,h0]; exact hx⟩
      exact hp.mono fun z hn hmem => hn (show F (chart x z)=∞ from interior_subset (s:=S) hmem)
    · exact mem_of_superset (hs.isOpen_compl.mem_nhds hz) (compl_subset_compl.mpr interior_subset)
  have he' : interior S=∅ := by
    by_contra hn
    obtain ⟨a,ha⟩ := hfinite
    have hu := (show IsClopen (interior S) from ⟨hclosed,isOpen_interior⟩).eq_univ
      (nonempty_iff_ne_empty.mpr hn)
    exact ha (show a∈S from interior_subset (show a∈interior S from hu ▸ mem_univ a))
  intro x H
  simpa only [he',mem_empty_iff_false] using (he x).mpr H

#print axioms no_open_pole_from_finite_value
end KiwiLean.R405.CompactCertificate



/-! # On a compact forward germ surface the genuine Schwarz oval is real algebraic
Both coordinates may take the spherical point at infinity. Compactness and
the isolated-zero principle first *derive* a finite pole set. Its nonemptiness
follows from two distinct values of the original Jordan curve. No separate
algebraic-dependence, finite-divisor, Riemann--Roch or sphere-uniformization
hypothesis is used. -/
namespace KiwiLean.R405.CompactCertificate
open Set Filter Function Topology Complex
open scoped OnePoint ComplexConjugate BigOperators
noncomputable section

theorem compact_spherical_schwarz_algebraic {X A : Type*} [TopologicalSpace X] [T1Space X]
    [CompactSpace X] [ConnectedSpace X] (F G : X → OnePoint ℂ) (hFc : Continuous F)
    (hGc : Continuous G) (chart : X → ℂ → X) (origin : ∀ x, chart x 0=x)
    (hop : ∀ x, Filter.map (chart x) (𝓝 0)=𝓝 x)
    (hret : ∀ x, ∀ᶠ z in 𝓝[≠] (0:ℂ), chart x z≠x)
    (hF : ∀ x, SphereHolRead (F ∘ chart x)) (hG : ∀ x, SphereHolRead (G ∘ chart x))
    (k : A → X) (v : A → ℂ) (hvN : ∃ a b, v a≠v b)
    (hvF : ∀ a, F (k a)=(v a : OnePoint ℂ)) (hvG : ∀ a, G (k a)=((conj (v a) : ℂ):OnePoint ℂ)) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p≠0 ∧ ∀ a,
      MvPolynomial.eval ![(v a).re,(v a).im] p=0 := by
  classical
  let S := F ⁻¹' ({∞}:Set (OnePoint ℂ)) ∪ G ⁻¹' {∞}
  obtain ⟨v0,v1,hdiff⟩ := hvN
  have hFn := no_open_pole_from_finite_value F hFc chart origin hop hF
    ⟨k v0,by rw [hvF]; exact OnePoint.coe_ne_infty _⟩
  have hGn := no_open_pole_from_finite_value G hGc chart origin hop hG
    ⟨k v0,by rw [hvG]; exact OnePoint.coe_ne_infty _⟩
  have hs : S.Finite := (finite_spherical_poles F hFc chart origin hop hF (fun x _ => hFn x)).union
    (finite_spherical_poles G hGc chart origin hop hG (fun x _ => hGn x))
  have hn : S.Nonempty := by
    by_contra he
    have H (x:X) : F x≠∞ := fun H => he ⟨x,Or.inl H⟩
    obtain ⟨c,hc⟩ := compact_complex_reads_constant (H:=affineRead ∘ F) fun x =>
      ⟨chart x,origin x,hop x,(hF x).1 (by simpa only [comp_apply,origin] using H x)⟩
    exact hdiff (by simpa [hvF] using (hc (k v0)).trans (hc (k v1)).symm)
  obtain ⟨q,mark,hmark⟩ := finite_mark_list hs hn
  have hnot (x:X) (hx:x∉range mark) : F x≠∞ ∧ G x≠∞ := by
    rw [hmark] at hx
    exact ⟨fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩
  have hreg (x:X) (hx:x∉range mark) :
      AnalyticAt ℂ ((affineRead ∘ F) ∘ chart x) 0 ∧ AnalyticAt ℂ ((affineRead ∘ G) ∘ chart x) 0 :=
    ⟨(hF x).1 (by simpa only [comp_apply,origin] using (hnot x hx).1),
     (hG x).1 (by simpa only [comp_apply,origin] using (hnot x hx).2)⟩
  obtain ⟨N,c,hc,hval⟩ := compact_meromorphic_pair_relation q mark (affineRead ∘ F)
    (affineRead ∘ G) chart origin hop hreg (fun i => (hF (mark i)).meromorphic)
      (fun i => (hG (mark i)).meromorphic) (fun i => by
        rw [hmark]; exact finite_mark_avoidance hs (hop _) (hret _))
  have hk (a:A) : k a∉range mark := by
    rw [hmark]; simp [S,hvF,hvG]
  obtain ⟨p,hp,H⟩ := real_polynomial_vanishing (T:=range v) c hc (by
    rintro z ⟨a,rfl⟩; simpa [hvF,hvG] using hval (k a) (hk a))
  exact ⟨p,hp,fun a => H (v a) (mem_range_self a)⟩

#print axioms compact_spherical_schwarz_algebraic
end
end KiwiLean.R405.CompactCertificate
