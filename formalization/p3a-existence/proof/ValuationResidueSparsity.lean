import AffineCellSparsityHandoff

namespace KiwiLean.P3a
open scoped BigOperators

def natResidueGrid {σ : Type*} (r : σ→ℕ) (m : ℕ) (x : σ→ℕ) : σ→ℕ :=
  fun i => r i+m*x i

theorem natResidueGrid_injective {σ : Type*} (r : σ→ℕ) (m : ℕ) (hm : 0<m) :
    Function.Injective (natResidueGrid r m) := by
  intro x y he
  funext i
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel (congrFun he i))

theorem subquadratic_support_residue_grid {σ : Type*} [Fintype σ]
    (e : (σ→ℕ)→ℤ) (r : σ→ℕ) (m : ℕ) (hm : 0<m)
    (hs : ∀ ε : ℝ, 0<ε → ∃ T₀ : ℕ, ∀ T≥T₀, ∀ F : Finset (σ→ℕ),
      (∀ v∈F, (∑ p,v p)≤T ∧ e v≠0) → (F.card:ℝ)≤ε*((T:ℝ)+1)^2) :
    ∀ ε : ℝ, 0<ε → ∃ T₀ : ℕ, ∀ T≥T₀, ∀ F : Finset (σ→ℕ),
      (∀ v∈F,(∑ p,v p)≤T ∧ e (natResidueGrid r m v)≠0) →
      (F.card:ℝ)≤ε*((T:ℝ)+1)^2 := by
  classical
  intro ε hε
  let R := ∑ i,r i
  let A : ℝ := (R:ℝ)+m+2
  have hA : 0<A := by dsimp [A]; positivity
  obtain ⟨T₀,hT₀⟩ := hs (ε/A^2) (by positivity)
  refine ⟨T₀,?_⟩
  intro T hT F hF
  let U := R+(m+1)*T
  have hTU : T≤U :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_left _ _)
  let g := natResidueGrid r m
  have hg (x : σ→ℕ) (hx : x∈F.image g) : (∑ i,x i)≤U ∧ e x≠0 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_ ,(hF v hv).2⟩
    simp only [g,natResidueGrid,Finset.sum_add_distrib,←Finset.mul_sum,U,R]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_left m (hF v hv).1).trans
      (Nat.mul_le_mul_right T (Nat.le_succ m))) _
  have HE := hT₀ U (hT.trans hTU) (F.image g) hg
  rw [Finset.card_image_of_injective _ (natResidueGrid_injective r m hm)] at HE
  have HU : (U:ℝ)+1≤A*((T:ℝ)+1) := by
    dsimp [U,A]
    push_cast
    have H₁ : 0≤(R:ℝ)*T := by positivity
    have H₂ : 0≤(T:ℝ) := by positivity
    have H₃ : 0≤(m:ℝ) := by positivity
    nlinarith only [H₁,H₂,H₃]
  have HP := pow_le_pow_left₀ (show 0≤(U:ℝ)+1 by positivity) HU 2
  refine HE.trans ((mul_le_mul_of_nonneg_left HP (show 0≤ε/A^2 by positivity)).trans_eq ?_)
  rw [mul_pow]
  field_simp [hA.ne']

#print axioms subquadratic_support_residue_grid
end KiwiLean.P3a
