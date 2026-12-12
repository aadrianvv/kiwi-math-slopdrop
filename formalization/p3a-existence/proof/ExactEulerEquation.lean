import IntegralEulerCoefficients
namespace KiwiLean.P3a
open PowerSeries ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable def scaleArithmeticAddHom : ArithmeticFunction ℤ →+ ArithmeticFunction ℤ where
  toFun := scaleArithmetic
  map_zero' := by ext n; change (n : ℤ)*0 = 0; simp
  map_add' f g := by
    ext n
    change (n : ℤ) * (f n + g n) = (n : ℤ) * f n + (n : ℤ) * g n
    ring

theorem scale_divisorDelta (k : ℕ) (hk : k ≠ 0) (c : ℤ) :
    scaleArithmetic (divisorDelta k hk c) = divisorDelta k hk (k*c) := by
  ext n
  change (n : ℤ) * (if n=k then c else 0) = if n=k then (k:ℤ)*c else 0
  split_ifs with h
  · rw [h]
  · simp

theorem delta_zsmul (k : ℕ) (hk : k ≠ 0) (c s : ℤ) :
    s • divisorDelta k hk c = divisorDelta k hk (s*c) := by
  ext n
  rw [arithmetic_zsmul_apply]
  change s * (if n=k then c else 0) = if n=k then s*c else 0
  split_ifs <;> simp

theorem delta_neg (k : ℕ) (hk : k ≠ 0) (c : ℤ) :
    -(divisorDelta k hk c) = divisorDelta k hk (-c) := by
  ext n
  change -(if n=k then c else 0) = if n=k then -c else 0
  split_ifs <;> simp

/-- The actual ordered-count identity yields an exact integral Euler
equation with unit weight at each input weight (with repetitions retained)
and a finite right side of total mass −1. -/
theorem normalized_counts_Euler_equation {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N C : ℕ) (hc : 0 < C) (hcount : ∀ n ≥ N, repCount w A n = C) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B = 1)
      (E : Multiset (ℕ × ℤ)) (hE : ∀ a ∈ E, 0 < a.1),
      (E.map Prod.snd).sum = -1 ∧
      (∑ i, divisorDelta (w i) (hw i).ne' 1) * integralEulerExponent (formalUnitOfSeries B hB) =
        (E.attach.map (fun a =>
          divisorDelta a.val.1 (hE a.val a.2).ne' a.val.2)).sum := by
  obtain ⟨B,hB,E,hE,hs,H⟩ := normalized_counts_dirichlet_reduction w hw A hA N C hc hcount
  let u := formalUnitOfSeries B hB
  have hu : PowerSeries.constantCoeff (u : PowerSeries ℤ) = 1 := by rw [coe_formalUnitOfSeries,hB]
  refine ⟨B,hB,E,hE,hs,scaleArithmetic_injective ?_⟩
  rw [scaleArithmetic_mul, scale_integralEulerExponent u hu]
  have hL : scaleArithmetic (∑ i, divisorDelta (w i) (hw i).ne' 1) =
      ∑ i, divisorDelta (w i) (hw i).ne' (w i) := by
    change scaleArithmeticAddHom _ = _
    rw [map_sum]
    simp only [scaleArithmeticAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, scale_divisorDelta, mul_one]
  rw [hL,mul_neg,H]
  change -((E.attach.map _).sum) = scaleArithmeticAddHom _
  rw [map_multiset_sum, ← Multiset.sum_map_neg,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  change -(a.val.2 • divisorDelta a.val.1 (hE a.val a.2).ne' (-(a.val.1:ℤ))) =
    scaleArithmetic (divisorDelta a.val.1 (hE a.val a.2).ne' a.val.2)
  rw [delta_zsmul,delta_neg, scale_divisorDelta]
  congr 2
  ring

#print axioms normalized_counts_Euler_equation
end KiwiLean.P3a
