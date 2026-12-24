import RayAffineEndpoints

namespace KiwiLean.P3a
open scoped BigOperators

structure IntAffine (σ : Type*) where
  slope : σ→ℤ
  intercept : ℤ

noncomputable def IntAffine.eval {σ : Type*} [Fintype σ] (f : IntAffine σ) (x : σ→ℤ) : ℤ :=
  (∑ i,f.slope i*x i)+f.intercept

noncomputable def IntAffine.residueFloor {σ : Type*} [Fintype σ]
    (f : IntAffine σ) (r : σ→ℤ) (M c : ℤ) : IntAffine σ where
  slope := fun i => (M/c)*f.slope i
  intercept := f.eval r/c

theorem affine_eval_residue_floor {σ : Type*} [Fintype σ]
    (f : IntAffine σ) (r q : σ→ℤ) (M c : ℤ) (hc : c≠0) (hd : c∣M) :
    f.eval (fun i => r i+M*q i)/c = (f.residueFloor r M c).eval q := by
  obtain ⟨d,rfl⟩ := hd
  have H : f.eval (fun i => r i+c*d*q i) =
      f.eval r + c*(∑ i,d*f.slope i*q i) := by
    unfold IntAffine.eval
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    have H : (∑ i,f.slope i*(c*d*q i)) = ∑ i,c*(d*f.slope i*q i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [H]
    ring
  rw [H,floor_affine_on_residue _ _ _ hc,IntAffine.residueFloor,IntAffine.eval,
    Int.mul_ediv_cancel_left d hc]
  simp only [IntAffine.eval]
  ring

theorem affine_eval_constant_residue {σ : Type*} [Fintype σ]
    (f : IntAffine σ) (r q : σ→ℤ) (M : ℤ) :
    f.eval (fun i => r i+M*q i) % M = f.eval r % M := by
  have H : f.eval (fun i => r i+M*q i) = f.eval r+M*(∑ i,f.slope i*q i) := by
    unfold IntAffine.eval
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    have H : (∑ i,f.slope i*(M*q i)) = ∑ i,M*(f.slope i*q i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [H]
    ring
  rw [H,Int.add_emod,Int.mul_emod_right,add_zero,Int.emod_emod]

#print axioms affine_eval_residue_floor
end KiwiLean.P3a
