import KiwiLean.R007.GeometricFourier
/-! Product synchronization with the actual independent geometric counts;
the estimate concerns the characteristic function of their *weighted
integer total*, not a Gaussian proxy. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset

def blockLaw {d:ℕ} (p:Fin d→unitInterval) : Measure (Fin d→ℕ) :=
  Measure.pi (fun i=>geometricMeasure (p i))

def blockCharge {d:ℕ} (b:ℕ) (x:Fin d→ℕ) : ℕ := ∑i,(b + i.val)*x i

private theorem phase_add (u v:ℝ) : phase (u+v)=phase u*phase v := by
  simp [phase, add_mul, Complex.exp_add]

private theorem phase_sum {ι : Type*} (s:Finset ι) (f:ι→ℝ) :
    phase (∑i ∈ s,f i)=∏i ∈ s,phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert i s hi hh => simp [hi,phase_add,hh]

theorem phase_pow (u:ℝ) (n:ℕ) : phase (u*(n:ℝ))=phase u^n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,phase_add,ih,pow_succ]

theorem block_characteristic {d:ℕ} (b:ℕ) (p:Fin d→unitInterval) (hp:∀i,p i≠0) (t:ℝ) :
    (∫ x, phase (2*t*(blockCharge b x:ℝ)) ∂blockLaw p) =
       ∏i,geomPhi (1-(p i:ℝ)) (((b:ℝ)+i.val)*t) := by
  have E (x:Fin d→ℕ) : phase (2*t*(blockCharge b x:ℝ)) =
      ∏i,phase (2*(((b:ℝ)+i.val)*t))^(x i) := by
    have V : 2*t*(blockCharge b x:ℝ) =
        ∑i:Fin d,(2*(((b:ℝ)+i.val)*t))*(x i:ℝ) := by
      simp only [blockCharge,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,mul_sum]
      apply sum_congr rfl; intro i _; ring
    rw [V,phase_sum]
    exact prod_congr rfl fun i _=>phase_pow _ _
  simp_rw [E]
  rw [blockLaw,integral_fintype_prod_eq_prod]
  exact prod_congr rfl fun i _ => integral_geom_phase _ (hp i) _

private theorem sin_sq_freq_abs (x t:ℝ) : Real.sin (x*|t|)^2=Real.sin (x*t)^2 := by
  rcases le_or_gt 0 t with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,mul_neg,Real.sin_neg,neg_sq]

theorem block_characteristic_bound (N b:ℕ) (hN:1≤N) (p:Fin (2*N)→unitInterval)
    (hp:∀i,p i≠0) (r₀:ℝ) (hr:0≤r₀) (hfloor:∀i,r₀≤1-(p i:ℝ))
    (t:ℝ) (hNy:|t|≤Real.pi/2) :
    ‖∫ x, phase (2*t*(blockCharge b x:ℝ)) ∂blockLaw p‖ ≤
      Real.exp (-(r₀/2) * ((N:ℝ)/16 * min 1 (((N:ℝ)*|t|)^2))) := by
  rw [block_characteristic b p hp,Complex.norm_prod]
  let w (i:Fin (2*N)) := Real.sin (((b:ℝ)+i.val)*t)^2
  have point (i:Fin (2*N)) : ‖geomPhi (1-(p i:ℝ)) (((b:ℝ)+i.val)*t)‖ ≤
        Real.exp (-(r₀/2)*w i) := by
    have hh : (0:ℝ)<(p i:ℝ) := lt_of_le_of_ne (p i).property.1 (by
      intro h; apply hp i; apply Subtype.ext; exact h.symm)
    have H := geomPhi_norm_le (1-(p i:ℝ)) (((b:ℝ)+i.val)*t)
      (sub_nonneg.mpr (p i).property.2) (by linarith)
    refine H.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [hfloor i]) (sq_nonneg _)
  have ws : ∑i:Fin (2*N), w i =
      ∑ j ∈ range (2*N),Real.sin ((b:ℝ)*|t|+(j:ℝ)*|t|)^2 := by
    unfold w
    rw [Fin.sum_univ_eq_sum_range (fun j=>Real.sin (((b:ℝ)+j)*t)^2)]
    apply sum_congr rfl; intro i _
    rw [←add_mul,sin_sq_freq_abs]
  calc
    _ ≤ ∏i,Real.exp (-(r₀/2)*w i) := prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>point i)
    _ = Real.exp (-(r₀/2)*∑i,w i) := by rw [mul_sum,Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (by linarith)
      rw [ws]
      exact consecutive_sine_energy N hN _ _ (abs_nonneg _) hNy

#print axioms block_characteristic
#print axioms block_characteristic_bound
end KiwiLean.R007.BlockFourier
