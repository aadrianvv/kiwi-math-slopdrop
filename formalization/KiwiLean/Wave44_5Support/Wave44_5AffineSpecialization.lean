module

public import KiwiLean.Wave44_5Support.Wave44_5OrbitArithmetic
public import KiwiLean.Wave44_5Support.Wave44_5AuxEvaluation

@[expose] public section

namespace KiwiLean.Wave44_5.AffineOrbit
open scoped BigOperators Topology NumberField
open Filter

theorem affine_contradiction {K : Type*} [Field K] [NumberField K]
    (j : K →ₐ[ℚ] ℂ) {q : ℕ} (hq : 1 ≤ q) {a b d : 𝓞 K} (hd : j (d:K) ≠ 0)
    {C : ℝ} (hC : 1 ≤ C)
    (hA : ∀ σ : K →ₐ[ℚ] ℂ, q*‖σ (a:K)‖+‖σ (d:K)‖ ≤ C)
    (hB : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (b:K)‖+‖σ (d:K)‖ ≤ C)
    (x y : ℕ → ℂ) (hx : x 0 = j (a:K) / j (d:K)) (hy : y 0 = j (b:K) / j (d:K))
    (xs : ∀ n, x (n+1) = x n ^ 2)
    (ys : ∀ n, y (n+1) = ((q:ℂ)*x n-1)*y n+(q:ℂ)*x n) (hα : ‖x 0‖ < 1)
    (aux : ∀ m : ℕ, 0 < m →
      ∃ (c : Fin (m+1) × Fin (m+1) → ℤ) (B : ℝ), 0 < B ∧
        ∀ᶠ n in atTop, let v := ∑ p, (c p:ℂ)*(x n)^p.1.val*(y n)^p.2.val
          v ≠ 0 ∧ ‖v‖ ≤ B*‖x n‖^(m*m)) : False := by
  let D := Fintype.card (K →ₐ[ℚ] ℂ)
  obtain ⟨m, hm, hratio⟩ := geometric_degree_choice (norm_nonneg _) hα D
  obtain ⟨c, B, hBpos, hc⟩ := aux m hm
  let S : ℝ := ∑ p, ‖(c p:ℂ)‖
  let r := ‖x 0‖^(m*m)*C^(2*m*D)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := hratio
  have hnorm (n : ℕ) : ‖x n‖ = ‖x 0‖^((2:ℕ)^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [xs,norm_pow,ih,pow_succ (2:ℕ),pow_mul]
  have h1 : ∀ᶠ n in atTop, 1 ≤ (B*S^(D-1))*r^((2:ℕ)^n) := by
    filter_upwards [hc] with n hn
    obtain ⟨hne,hsmall⟩ := hn
    have H := affine_arithmetic_lower j hq hd hC hA hB x y hx hy xs ys c n hne
    dsimp only at H
    change 1 ≤ _ * (S^(D-1) * (C^((2:ℕ)^n))^(2*m*D)) at H
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine H.trans ?_
    calc
      _ ≤ (B*‖x n‖^(m*m)) * (S^(D-1) * (C^((2:ℕ)^n))^(2*m*D)) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by
        rw [hnorm,show (‖x 0‖^((2:ℕ)^n))^(m*m) = (‖x 0‖^(m*m))^((2:ℕ)^n) by
          rw [← pow_mul,← pow_mul,Nat.mul_comm]]
        rw [show (C^((2:ℕ)^n))^(2*m*D) = (C^(2*m*D))^((2:ℕ)^n) by
          rw [← pow_mul,← pow_mul,Nat.mul_comm]]
        rw [show r = ‖x 0‖^(m*m)*C^(2*m*D) from rfl, mul_pow]
        ring
  have hlim0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))
  have hlim : Tendsto (fun n : ℕ => (B*S^(D-1))*r^((2:ℕ)^n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hlim0.const_mul (B*S^(D-1))
  have hlt : ∀ᶠ n in atTop, (B*S^(D-1))*r^((2:ℕ)^n) < 1 :=
    hlim.eventually_lt tendsto_const_nhds zero_lt_one
  obtain ⟨_, hn, hn'⟩ := (h1.and hlt).exists
  exact (not_lt_of_ge hn) hn'

#print axioms affine_contradiction

theorem transcendental_of_affine_aux {q : ℕ} (hq : 1 ≤ q) (x y : ℕ → ℂ)
    (xs : ∀ n, x (n+1) = x n ^ 2)
    (ys : ∀ n, y (n+1) = ((q:ℂ)*x n-1)*y n+(q:ℂ)*x n)
    (hα : ‖x 0‖ < 1) (ha : IsAlgebraic ℚ (x 0))
    (aux : ∀ m : ℕ, 0 < m →
      ∃ (c : Fin (m+1) × Fin (m+1) → ℤ) (B : ℝ), 0 < B ∧
        ∀ᶠ n in atTop, let v := ∑ p, (c p:ℂ)*(x n)^p.1.val*(y n)^p.2.val
          v ≠ 0 ∧ ‖v‖ ≤ B*‖x n‖^(m*m)) :
    Transcendental ℚ (y 0) := by
  intro hb
  classical
  let K := IntermediateField.adjoin ℚ ({x 0,y 0} : Set ℂ)
  let : NumberField K :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral }
  let j : K →ₐ[ℚ] ℂ := K.val
  let x₀ : K := ⟨x 0,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let y₀ : K := ⟨y 0,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  obtain ⟨a₀,d₁,hd₁,ha₀⟩ := IsFractionRing.div_surjective (𝓞 K) x₀
  obtain ⟨b₀,d₂,hd₂,hb₀⟩ := IsFractionRing.div_surjective (𝓞 K) y₀
  let d := d₁*d₂
  let a := a₀*d₂
  let b := b₀*d₁
  have hd₁' : j (d₁:K) ≠ 0 := (map_ne_zero_iff j j.injective).mpr
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₁)
  have hd₂' : j (d₂:K) ≠ 0 := (map_ne_zero_iff j j.injective).mpr
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₂)
  have hd : j (d:K) ≠ 0 := by
    change j ((algebraMap (𝓞 K) K) (d₁*d₂)) ≠ 0
    simpa only [map_mul] using mul_ne_zero hd₁' hd₂'
  have ea' := congrArg j ha₀
  have eb' := congrArg j hb₀
  have ea : x 0 = j (a:K) / j (d:K) := by
    change j x₀ = _
    rw [← ea']
    change j ((a₀:K)/(d₁:K)) = _
    rw [show j ((a₀:K)/(d₁:K)) = j (a₀:K) / j (d₁:K) from map_div₀ j.toRingHom _ _]
    change j (a₀:K) / j (d₁:K) =
      j (algebraMap (𝓞 K) K (a₀*d₂)) / j (algebraMap (𝓞 K) K (d₁*d₂))
    simp only [map_mul]
    field_simp
  have eb : y 0 = j (b:K) / j (d:K) := by
    change j y₀ = _
    rw [← eb']
    change j ((b₀:K)/(d₂:K)) = _
    rw [show j ((b₀:K)/(d₂:K)) = j (b₀:K) / j (d₂:K) from map_div₀ j.toRingHom _ _]
    change j (b₀:K) / j (d₂:K) =
      j (algebraMap (𝓞 K) K (b₀*d₁)) / j (algebraMap (𝓞 K) K (d₁*d₂))
    simp only [map_mul]
    field_simp
  let C := 1 + ∑ σ : K →ₐ[ℚ] ℂ, (q*‖σ (a:K)‖+‖σ (b:K)‖+‖σ (d:K)‖)
  have hc : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hC' (σ : K →ₐ[ℚ] ℂ) : q*‖σ (a:K)‖+‖σ (b:K)‖+‖σ (d:K)‖ ≤ C := by
    apply (Finset.single_le_sum (f := fun σ : K →ₐ[ℚ] ℂ =>
      q*‖σ (a:K)‖+‖σ (b:K)‖+‖σ (d:K)‖) (fun _ _ => by positivity)
      (Finset.mem_univ σ)).trans
    unfold C
    linarith
  exact affine_contradiction j hq hd hc
    (fun σ => by linarith [hC' σ,norm_nonneg (σ (b:K))])
    (fun σ => by linarith [hC' σ, mul_nonneg (by positivity : 0 ≤ (q:ℝ)) (norm_nonneg (σ (a:K)))])
    x y ea eb xs ys hα aux

#print axioms transcendental_of_affine_aux
end KiwiLean.Wave44_5.AffineOrbit
