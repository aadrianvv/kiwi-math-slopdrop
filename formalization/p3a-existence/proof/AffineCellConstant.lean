import AffineCellDickson
import BoundedPolynomialGrid

namespace KiwiLean.P3a
open scoped BigOperators

theorem latticeForm_nsmul {σ : Type*} [Fintype σ] (c : σ→ℤ) (d : σ→ℕ) (n : ℕ) :
    latticeForm c (n • d) = (n:ℤ)*latticeForm c d := by
  induction n with
  | zero => simp [latticeForm]
  | succ n ih => rw [succ_nsmul,latticeForm_add,ih,Nat.cast_succ,add_mul,one_mul]

theorem bounded_polynomial_on_affine_cell_translate_constant {σ τ : Type*}
    [Fintype σ] (A : τ→σ→ℤ) (b : τ→ℤ) (P : MvPolynomial σ ℝ) (M : ℝ)
    (hM : ∀ x : σ→ℕ, (∀ i,b i≤latticeForm (A i) x) →
      |MvPolynomial.eval (fun j => (x j:ℝ)) P|≤M)
    (w d : σ→ℕ) (hw : ∀ i,b i≤latticeForm (A i) w) (hd : ∀ i,0≤latticeForm (A i) d) :
    MvPolynomial.eval (fun j => (((w+d) j:ℕ):ℝ)) P =
      MvPolynomial.eval (fun j => (w j:ℝ)) P := by
  let Q := polyLine P (fun j => w j) (fun j => d j)
  have he (n : ℕ) :
      Q.eval (n:ℝ)=MvPolynomial.eval (fun j => (((w+n • d) j:ℕ):ℝ)) P := by
    dsimp only [Q]
    rw [polyLine_eval]
    apply congrArg (fun y => MvPolynomial.eval y P)
    funext j
    simp [Pi.add_apply,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,mul_comm]
  have H (n : ℕ) : |Q.eval (n:ℝ)|≤M := by
    rw [he]
    apply hM
    intro i
    rw [latticeForm_add,latticeForm_nsmul]
    exact (hw i).trans (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg n) (hd i)))
  have hQ := bounded_real_polynomial_nat_is_constant Q M H
  have H₀ := he 0
  have H₁ := he 1
  simp only [Nat.cast_zero,zero_nsmul,add_zero] at H₀
  simp only [Nat.cast_one,one_nsmul] at H₁
  rw [←H₀,←H₁,hQ,Polynomial.eval_C,Polynomial.eval_C]

theorem affine_cell_nonzero_support_finite_translates {σ τ : Type*} [Fintype σ] [Fintype τ]
    (A : τ→σ→ℤ) (b : τ→ℤ) (P : MvPolynomial σ ℝ)
    (e : (σ→ℕ)→ℤ) (M : ℝ) (hM : ∀ x, |(e x:ℝ)|≤M)
    (he : ∀ x : σ→ℕ, (∀ i,b i≤latticeForm (A i) x) → (e x:ℝ)=MvPolynomial.eval (fun j => (x j:ℝ)) P) :
    ∃ B : Finset (σ→ℕ), (∀ w∈B,(∀ i,b i≤latticeForm (A i) w) ∧ e w≠0) ∧
      ∀ x : σ→ℕ, ((∀ i,b i≤latticeForm (A i) x) ∧ e x≠0) ↔
        ∃ w∈B,∃ d : σ→ℕ,x=w+d ∧ ∀ i,0≤latticeForm (A i) d := by
  classical
  obtain ⟨T,hT,hCov⟩ := affine_lattice_cell_finite_translates A b
  let B := T.filter (fun w => e w≠0)
  have H (w d : σ→ℕ) (hw : w∈T) (hd : ∀ i,0≤latticeForm (A i) d) :
      e (w+d)=e w := by
    have hx : ∀ i,b i≤latticeForm (A i) (w+d) := by
      intro i
      rw [latticeForm_add]
      exact (hT w hw i).trans (le_add_of_nonneg_right (hd i))
    have Hb := bounded_polynomial_on_affine_cell_translate_constant A b P M
      (fun x hx => by rw [←he x hx]; exact hM x) w d (hT w hw) hd
    rw [←he _ hx,←he w (hT w hw)] at Hb
    exact_mod_cast Hb
  refine ⟨B,fun w hw => ⟨hT w (Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩,?_⟩
  intro x
  constructor
  · intro ⟨hx,hxe⟩
    obtain ⟨w,hw,d,rfl,hd⟩ := (hCov x).mp hx
    refine ⟨w,Finset.mem_filter.mpr ⟨hw,?_⟩,d,rfl,hd⟩
    rwa [H w d hw hd] at hxe
  · rintro ⟨w,hw,d,rfl,hd⟩
    have ⟨hwt,hwe⟩ := Finset.mem_filter.mp hw
    exact ⟨(hCov _).mpr ⟨w,hwt,d,rfl,hd⟩,by rwa [H w d hwt hd]⟩

#print axioms affine_cell_nonzero_support_finite_translates
end KiwiLean.P3a
