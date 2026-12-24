import KiwiLean.S0007.WeightedComparisons

/-!
Sharp normalization comparisons for corridor replacement and extra
attachments (S0007 shape manuscript, equations (6) and (7)).
The graph-specific resistance bounds remain explicit hypotheses.
-/
open scoped BigOperators
namespace KiwiLean.S0007
noncomputable section
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

def onSet (d : V → ℝ) (A : Finset V) (i : V) : ℝ :=
  if i ∈ A then d i else 0

def massOn (d : V → ℝ) (A : Finset V) : ℝ :=
  weightMass (onSet d A)

/-- A uniform decrease of resistance by κ across two disjoint sets costs at
least κ times the product of their degree masses in the unnormalized objective.
-/
theorem cross_loss {d : V → ℝ} {R₀ R : V → V → ℝ}
    (A B : Finset V) (κ : ℝ) (hAB : Disjoint A B)
    (hd : ∀ i, 0 ≤ d i)
    (hRay : ∀ i j, d i*d j*R i j ≤ d i*d j*R₀ i j)
    (hcross : ∀ i∈A, ∀ j∈B, R i j+κ ≤ R₀ i j)
    (hcross' : ∀ j∈B, ∀ i∈A, R j i+κ ≤ R₀ j i) :
    weightedNumerator d R ≤ weightedNumerator d R₀ - κ*massOn d A*massOn d B := by
  have point (i j : V) :
      onSet d A i * onSet d B j * κ + onSet d B i * onSet d A j * κ ≤
        d i*d j*R₀ i j-d i*d j*R i j := by
    have hij := hRay i j
    by_cases hi : i ∈ A
    · have hni : i ∉ B := fun h ↦ (Finset.disjoint_left.mp hAB) hi h
      by_cases hj : j ∈ B
      · have hk := mul_le_mul_of_nonneg_left (hcross i hi j hj) (mul_nonneg (hd i) (hd j))
        simp [onSet, hi, hni, hj]
        linarith only [hk]
      · simp [onSet, hi, hni, hj]
        linarith only [hij]
    · by_cases hi' : i ∈ B
      · by_cases hj : j ∈ A
        · have hk := mul_le_mul_of_nonneg_left (hcross' i hi' j hj) (mul_nonneg (hd i) (hd j))
          simp [onSet, hi, hi', hj]
          linarith only [hk]
        · simp [onSet, hi, hi', hj]
          linarith only [hij]
      · simp [onSet, hi, hi']
        linarith only [hij]
  have hsum : weightSum (onSet d A) (onSet d B) (fun _ _ ↦ κ) +
        weightSum (onSet d B) (onSet d A) (fun _ _ ↦ κ) ≤
        weightSum d d R₀-weightSum d d R := by
    unfold weightSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ point i j
  simp only [weightSum_const] at hsum
  unfold weightedNumerator massOn
  linarith only [hsum]

/-- Sharp form of manuscript equation (6), preserving an old-pair loss L.
-/
theorem added_mass_with_loss {d δ : V → ℝ} {R₀ R : V → V → ℝ} {n L : ℝ}
    (hM : 0 < weightMass d) (hδ : ∀ i, 0 ≤ δ i)
    (hd : ∀ i, 0 ≤ d i) (hK : 0 ≤ weightedK d R₀)
    (hR : ∀ i j, R i j ≤ n) (hn : 0 ≤ n)
    (hLoss : weightedNumerator d R ≤ weightedNumerator d R₀ - L) :
    weightedK (d+δ) R ≤ weightedK d R₀ + n*weightMass δ -
      L/(weightMass d+weightMass δ) := by
  let M := weightMass d
  let Ξ := weightMass δ
  let K := weightedK d R₀
  have hΞ : 0 ≤ Ξ := Finset.sum_nonneg fun i hi ↦ hδ i
  have hM' : 0 < M+Ξ := by dsimp [M]; linarith
  have cross := weightSum_bounded hd hδ hR
  have cross' := weightSum_bounded hδ hd hR
  have new := weightSum_bounded hδ hδ hR
  have hMK : weightedNumerator d R₀ = M*K := by
    dsimp [M,K,weightedK]
    field_simp [ne_of_gt hM]
  have hnum : weightedNumerator (d+δ) R ≤ M*K+n*(M*Ξ+Ξ^2/2)-L := by
    rw [hMK] at hLoss
    unfold weightedNumerator at hLoss ⊢
    simp only [weightSum_add_left, weightSum_add_right]
    change weightSum d d R / 2 ≤ M*K-L at hLoss
    linarith only [hLoss,cross,cross',new,
      show n * weightMass d * weightMass δ = n*M*Ξ by rfl,
      show n * weightMass δ * weightMass d = n*Ξ*M by rfl,
      show n * weightMass δ * weightMass δ = n*Ξ*Ξ by rfl]
  change weightedNumerator (d+δ) R / weightMass (d+δ) ≤ K+n*Ξ-L/(M+Ξ)
  rw [weightMass_add]
  change weightedNumerator (d+δ) R / (M+Ξ) ≤ _
  apply (div_le_iff₀ hM').2
  field_simp [ne_of_gt hM']
  have hK' : 0 ≤ K := hK
  have p := mul_nonneg hK' hΞ
  have q := mul_nonneg hn (sq_nonneg Ξ)
  nlinarith only [hnum,p,q]

theorem weightSum_nonneg {d e : V → ℝ} {R : V → V → ℝ}
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i) (hR : ∀ i j, 0 ≤ R i j) :
    0 ≤ weightSum d e R := by
  unfold weightSum
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hd i) (he j)) (hR i j)

/-- Inserting new degree mass, while increasing the old-pair numerator by L,
improves the normalized objective by at least (L−KΞ)/(M+Ξ).
For r subdivision vertices one takes Ξ=2r, L=r W₁W₂. -/
theorem subdivision_comparison {d δ : V → ℝ} {R₀ R : V → V → ℝ} {L : ℝ}
    (hM : 0 < weightMass d) (hδ : ∀ i, 0 ≤ δ i)
    (hd : ∀ i, 0 ≤ d i) (hR : ∀ i j, 0 ≤ R i j)
    (hGain : weightedNumerator d R₀ + L ≤ weightedNumerator d R) :
    (L-weightedK d R₀*weightMass δ)/(weightMass d+weightMass δ) ≤
      weightedK (d+δ) R - weightedK d R₀ := by
  let M := weightMass d
  let Ξ := weightMass δ
  let K := weightedK d R₀
  have hΞ : 0 ≤ Ξ := Finset.sum_nonneg fun i hi ↦ hδ i
  have hM' : 0 < M+Ξ := by dsimp [M]; linarith
  have cross := weightSum_nonneg hd hδ hR
  have cross' := weightSum_nonneg hδ hd hR
  have new := weightSum_nonneg hδ hδ hR
  have hMK : weightedNumerator d R₀ = M*K := by
    dsimp [M,K,weightedK]
    field_simp [ne_of_gt hM]
  have hnum : M*K+L ≤ weightedNumerator (d+δ) R := by
    rw [hMK] at hGain
    unfold weightedNumerator at hGain ⊢
    simp only [weightSum_add_left, weightSum_add_right]
    linarith only [hGain,cross,cross',new]
  change (L-K*Ξ)/(M+Ξ) ≤ weightedNumerator (d+δ) R / weightMass (d+δ) - K
  rw [weightMass_add]
  change _ ≤ weightedNumerator (d+δ) R / (M+Ξ) - K
  apply le_of_mul_le_mul_right _ hM'
  field_simp [ne_of_gt hM']
  nlinarith only [hnum]

#print axioms cross_loss
#print axioms added_mass_with_loss
#print axioms subdivision_comparison

end
end KiwiLean.S0007
