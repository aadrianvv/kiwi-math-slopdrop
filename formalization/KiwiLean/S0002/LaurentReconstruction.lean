import KiwiLean.S0002.PerturbationBands
import KiwiLean.S0002.FourierPairing

/-! True physical profiles recover their finite real harmonic series, with
the zero and low modes still visible at this stage. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Complex Real CircleLaurent LaurentPolynomial MeasureTheory Jacobi
open scoped ComplexConjugate

private theorem split_symmetric {M : Type*} [AddCommMonoid M] (u : ℤ→M) (d : ℕ) :
  (∑ n ∈ Finset.Icc (-(d:ℤ)) d,u n) = u 0+∑ n∈Finset.Icc 1 d,(u n+u (-(n:ℤ))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have I : Finset.Icc (-((d+1:ℕ):ℤ)) (d+1:ℕ) =
        insert (-((d+1:ℕ):ℤ)) (insert ((d+1:ℕ):ℤ) (Finset.Icc (-(d:ℤ)) d)) := by ext n;simp;omega
    have J : Finset.Icc 1 (d+1)=insert (d+1) (Finset.Icc 1 d) := by ext n;simp;omega
    rw [I,J,Finset.sum_insert (by simp;omega),Finset.sum_insert (by simp),
      Finset.sum_insert (by simp),ih];abel

private theorem poly_to_sum (p : Λ) {d : ℕ} (bd : Band d p) :
    p=∑ n∈Finset.Icc (-(d:ℤ)) d,C (p.coeff n)*T n := by
  classical
  ext n; simp_rw [← single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,Finset.sum_apply']
  rw [Finset.sum_eq_single n (fun k _ hk ↦ Finsupp.single_eq_of_ne' hk)];simp
  intro h; rw [Finsupp.single_eq_same];by_contra non
  exact h (Finset.mem_Icc.mpr ⟨(bd n non).1,(bd n non).2.1⟩)

private theorem negcoeff {f : ℝ→ℝ} {p : Λ} (E : ∀ t : ℝ, (f t:ℂ)=onCircle p t)
    (hi : IntervalIntegrable f volume 0 T₀) (m : ℤ) : p.coeff (-m)=conj (p.coeff m) := by
  rw [←physical_coeff f p E,←physical_coeff f p E,Spectral.coeff_pair hi,Spectral.coeff_pair hi]
  have c : Spectral.cosine f (-m)=Spectral.cosine f m := by simp [Spectral.cosine]
  have s : Spectral.sine f (-m)= -Spectral.sine f m := by simp [Spectral.sine,neg_mul]
  rw [c,s,Complex.real_smul,Complex.real_smul]
  simp only [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

theorem reconstruct {f : ℝ→ℝ} {p : Λ} {d : ℕ} (E : ∀ t : ℝ, (f t:ℂ)=onCircle p t)
    (bd : Band d p) (hi : IntervalIntegrable f volume 0 T₀) (t : ℝ) :
    f t = (p.coeff 0).re+expansion (Finset.Icc 1 d) (amp p) t := by
  let u (k : ℤ) := p.coeff k*fourier k (t:AddCircle T₀)
  have e : (f t:ℂ)=∑ n∈Finset.Icc (-(d:ℤ)) d,u n := by
    rw [E,onCircle]; nth_rw 1 [poly_to_sum p bd]; rw [map_sum]
    apply Finset.sum_congr rfl;intro n _
    change onCircle (C (p.coeff n)*T n) (t:AddCircle T₀)=_
    change eval₂ _ _ (C (p.coeff n)*T n)=_
    rw [map_mul];exact congrArg₂ (·*·) (eval_const _ _) (eval_monomial _ _)
  have pair (k : ℕ) : (u k+u (-(k:ℤ))).re=harmonic k (amp p k) t := by
    unfold u
    rw [negcoeff E hi,fourier_neg,←map_mul,character]
    rw [Complex.add_conj]
    simp only [Int.cast_natCast,harmonic,amp]
    generalize Real.cos ((k:ℝ)*t)=C
    generalize Real.sin ((k:ℝ)*t)=S
    simp [Complex.mul_re];ring
  rw [split_symmetric] at e
  have K := congrArg Complex.re e
  simpa only [Complex.ofReal_re,Complex.add_re,Complex.re_sum,pair,show u 0=p.coeff 0 by
    change p.coeff 0*fourier 0 (t:AddCircle T₀)=_;rw [fourier_zero,mul_one],expansion] using K

private theorem filter_parity {p : Λ} {d : ℕ} (bd : Band d p) (t : ℝ) :
    expansion (Finset.Icc 1 d) (amp p) t=
      expansion ((Finset.Icc 1 d).filter fun m ↦ m%2=d%2) (amp p) t := by
  symm;apply Finset.sum_subset (Finset.filter_subset _ _)
  intro m hm hn
  have ne : m%2 ≠ d%2 := by intro e; exact hn (Finset.mem_filter.mpr ⟨hm,e⟩)
  have z : p.coeff (m:ℤ)=0 := by by_contra nz;have := (bd m nz).2.2;omega
  simp [harmonic,amp,z]

def used := Finset.Icc 3 24
def evens := used.filter (fun m ↦ m%2=0)
def odds := used.filter (fun m ↦ m%2≠0)

/-- The constant and 2nd modes are deliberately retained. -/
theorem physicalF_eq (e g : Vec) (t : ℝ) : physicalF e g t =
    ((Fpoly e g).coeff 0).re + expansion (insert 2 evens) (amp (Fpoly e g)) t := by
  have I : IntervalIntegrable (physicalF e g) volume 0 T₀ :=
    ((Perturbation.smooth_perturbation 1).continuous.comp (continuous_pi fun i ↦ by unfold circle; fun_prop)).intervalIntegrable ..
  rw [reconstruct (eval_F e g) (true_F_band e g) I,filter_parity (true_F_band e g)]
  rw [show (Finset.Icc 1 24).filter (fun m : ℕ ↦ m%2=24%2)=insert 2 evens by decide]

/-- The first normal harmonic is deliberately retained. -/
theorem physicalA_eq (e g n : Vec) (t : ℝ) : physicalA e g n t =
    expansion (insert 1 odds) (amp (Apoly e g n)) t := by
  have P := (Perturbation.smooth_perturbation 1).continuous_fderiv (by simp)
  have I : IntervalIntegrable (physicalA e g n) volume 0 T₀ :=
    ((P.comp (continuous_pi fun i ↦ by unfold circle; fun_prop)).clm_apply continuous_const).intervalIntegrable ..
  have z : (Apoly e g n).coeff 0=0 := by by_contra ne;have := (true_A_band e g n 0 ne).2.2;omega
  rw [reconstruct (eval_A e g n) (true_A_band e g n) I,filter_parity (true_A_band e g n),z];simp only [zero_re,zero_add]
  rw [show (Finset.Icc 1 23).filter (fun m : ℕ ↦ m%2=23%2)=insert 1 odds by decide]

#print axioms reconstruct
#print axioms physicalF_eq
#print axioms physicalA_eq
end
end KiwiLean.S0002.PhysicalFourier
