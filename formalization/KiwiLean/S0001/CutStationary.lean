import KiwiLean.S0001.CutGenerator

/-! Existence of a strictly positive stationary probability without measure
theory. A killed-generator inverse gives a nonnegative occupation functional;
its weights have balanced flows, and irreducibility forces each positive. -/
open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

def cutDelta (x : V) : V → ℝ := fun z ↦ if z = x then 1 else 0

def zeroAt (y : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := if x = y then 0 else f x
  map_add' f g := by
    funext x
    by_cases h : x = y <;> simp [h]
  map_smul' c f := by
    funext x
    by_cases h : x = y <;> simp [h]

def fullL (q : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ z, q x z * (f x - f z)

def occupation (q : V → V → ℝ) (y : V) (K : (V → ℝ) ≃ₗ[ℝ] (V → ℝ)) :
    (V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f y + ∑ z, q y z * (K.symm (zeroAt y f) z)
  map_add' f g := by
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ ↦ by ring

omit [Fintype V] in
lemma cutDelta_nonneg (x : V) : ∀ z, 0 ≤ cutDelta x z := by
  intro z
  by_cases h : z = x <;> simp [cutDelta, h]

omit [Fintype V] in
lemma zeroAt_nonneg (f : V → ℝ) (y : V) (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ zeroAt y f x := by
  intro x
  by_cases h : x = y <;> simp [zeroAt, h, hf]

lemma occupation_positive (q : V → V → ℝ) (y : V) (ha : ∀ x z, 0 ≤ q x z)
    (hi : Poisson.cutIrreducible q) (K : (V → ℝ) ≃ₗ[ℝ] (V → ℝ))
    (hK : K.toLinearMap = Poisson.killed q y) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ occupation q y K f := by
  have he : Poisson.killed q y (K.symm (zeroAt y f)) = zeroAt y f := by
    rw [← hK]
    exact K.apply_symm_apply _
  have hn := Poisson.nonnegative_of_killed_nonnegative q y (K.symm (zeroAt y f)) ha hi
    (by intro x; rw [he]; exact zeroAt_nonneg f y hf x)
  exact add_nonneg (hf y) (Finset.sum_nonneg fun z _ ↦ mul_nonneg (ha y z) (hn z))

lemma occupation_mass_at_anchor (q : V → V → ℝ) (y : V)
    (K : (V → ℝ) ≃ₗ[ℝ] (V → ℝ)) :
    occupation q y K (cutDelta y) = 1 := by
  have he : zeroAt y (cutDelta y) = 0 := by
    ext x
    by_cases h : x = y <;> simp [zeroAt, cutDelta, h]
  show cutDelta y y + ∑ z, q y z * (K.symm (zeroAt y (cutDelta y)) z) = 1
  simp [he, cutDelta]

lemma occupation_sum (q : V → V → ℝ) (y : V) (K : (V → ℝ) ≃ₗ[ℝ] (V → ℝ))
    (f : V → ℝ) :
    occupation q y K f = ∑ x, (occupation q y K (cutDelta x)) * f x := by
  have hf : f = ∑ x, f x • cutDelta x := by
    funext z
    rw [Finset.sum_apply]
    simp [cutDelta, mul_ite]
  conv_lhs => rw [hf]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

omit [DecidableEq V] in
lemma fullL_shift (q : V → V → ℝ) (f : V → ℝ) (a : ℝ) :
    fullL q (fun x ↦ f x - a) = fullL q f := by
  funext x
  unfold fullL
  exact Finset.sum_congr rfl fun z _ ↦ by ring

lemma killed_shift (q : V → V → ℝ) (y : V) (f : V → ℝ) :
    Poisson.killed q y (fun x ↦ f x - f y) = zeroAt y (fullL q f) := by
  funext x
  rw [Poisson.killed_apply]
  by_cases h : x = y
  · subst x
    simp [zeroAt]
  · simp [zeroAt, h, fullL]

lemma occupation_killed (q : V → V → ℝ) (y : V)
    (K : (V → ℝ) ≃ₗ[ℝ] (V → ℝ)) (hK : K.toLinearMap = Poisson.killed q y)
    (f : V → ℝ) : occupation q y K (fullL q f) = 0 := by
  have he : K.symm (zeroAt y (fullL q f)) = fun x ↦ f x - f y := by
    apply K.injective
    rw [K.apply_symm_apply]
    exact (killed_shift q y f).symm.trans (congrArg (fun M ↦ M (fun x ↦ f x - f y)) hK.symm)
  show fullL q f y + ∑ z, q y z * (K.symm (zeroAt y (fullL q f)) z) = 0
  rw [he]
  unfold fullL
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun z _ ↦ by ring

lemma fullL_delta (q : V → V → ℝ) (x z : V) :
    fullL q (cutDelta z) x = cutDelta z x * (∑ t, q x t) - q x z := by
  unfold fullL cutDelta
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  · ring
  · simp [mul_ite]

lemma occupation_stationary (q : V → V → ℝ) (y : V)
    (K : (V → ℝ) ≃ₗ[ℝ] (V → ℝ)) (hK : K.toLinearMap = Poisson.killed q y) :
    rateStationary (fun x ↦ occupation q y K (cutDelta x)) q := by
  intro z
  have he := occupation_killed q y K hK (cutDelta z)
  rw [occupation_sum] at he
  simp_rw [fullL_delta, mul_sub, Finset.sum_sub_distrib] at he
  let w : V → ℝ := fun x ↦ occupation q y K (cutDelta x)
  change (∑ x, w x * (cutDelta z x * ∑ t, q x t)) - ∑ x, w x * q x z = 0 at he
  have he1 : (∑ x, w x * (cutDelta z x * ∑ t, q x t)) = w z * ∑ t, q z t := by
    calc
      _ = ∑ x, if x = z then w x * ∑ t, q x t else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = z <;> simp [cutDelta, hx]
      _ = _ := by simp
  rw [he1] at he
  change w z * (∑ t, q z t) = ∑ x, w x * q x z
  linarith

omit [DecidableEq V] in
lemma stationary_positive (q : V → V → ℝ) (hi : Poisson.cutIrreducible q)
    (hq : ∀ x z, 0 ≤ q x z) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hstat : rateStationary w q) (hpos : ∃ y, 0 < w y) : ∀ x, 0 < w x := by
  intro x
  by_contra! hnp
  let A : Finset V := univ.filter (fun x ↦ 0 < w x)
  have he : ∀ x, x ∈ A ↔ 0 < w x := by intro x; simp [A]
  obtain ⟨y, hy⟩ := hpos
  have hne : A.Nonempty := ⟨y, (he y).2 hy⟩
  have hproper : A ≠ univ := by
    intro ht
    exact (not_lt_of_ge hnp) ((he x).1 (ht ▸ mem_univ _))
  obtain ⟨u, hu, v, hv, hp⟩ := hi A hne hproper
  have hwzero : w v = 0 := le_antisymm (le_of_not_gt (fun hp ↦ hv ((he v).2 hp))) (hw v)
  have hps : 0 < ∑ z, w z * q z v := by
    apply Finset.sum_pos'
    · exact fun z _ ↦ mul_nonneg (hw z) (hq z v)
    · exact ⟨u, mem_univ u, mul_pos ((he u).1 hu) hp⟩
  have hh := hstat v
  rw [hwzero, zero_mul] at hh
  linarith

/-- Finite irreducible nonnegative jump rates have a strictly positive invariant
    probability. No stochastic-process or compactness axioms are required. -/
theorem exists_positive_rate_stationary [Nonempty V] (q : V → V → ℝ)
    (ha : ∀ x z, 0 ≤ q x z) (hi : Poisson.cutIrreducible q) :
    ∃ w : V → ℝ, (∀ x, 0 < w x) ∧ (∑ x, w x = 1) ∧ rateStationary w q := by
  let y : V := Classical.choice inferInstance
  let K := LinearEquiv.ofBijective (Poisson.killed q y)
    ⟨Poisson.killed_injective q y ha hi,
      (LinearMap.injective_iff_surjective).mp (Poisson.killed_injective q y ha hi)⟩
  have hK : K.toLinearMap = Poisson.killed q y := rfl
  let w : V → ℝ := fun x ↦ occupation q y K (cutDelta x)
  have hw : ∀ x, 0 ≤ w x := fun x ↦ occupation_positive q y ha hi K hK _ (cutDelta_nonneg x)
  have hy : w y = 1 := occupation_mass_at_anchor q y K
  have hstat : rateStationary w q := occupation_stationary q y K hK
  have hp := stationary_positive q hi ha w hw hstat ⟨y, by linarith⟩
  let T : ℝ := ∑ x, w x
  have hT : 0 < T := by
    apply Finset.sum_pos'
    · exact fun x _ ↦ hw x
    · exact ⟨y, mem_univ y, hp y⟩
  refine ⟨fun x ↦ w x / T, fun x ↦ div_pos (hp x) hT, ?_, ?_⟩
  · simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    change T * T⁻¹ = 1
    exact mul_inv_cancel₀ (ne_of_gt hT)
  · intro x
    simp_rw [div_eq_mul_inv]
    have hh := hstat x
    have hr : (∑ z, w z * T⁻¹ * q z x) = T⁻¹ * (∑ z, w z * q z x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hr, ← hh]
    ring

lemma rateStationary_signed (Q : V → V → ℝ) (w : V → ℝ)
    (hQ : IsGenerator Q) (hstat : rateStationary w (jumpRates Q)) :
    IsStationary w Q := by
  intro x
  have hout : ∑ z, jumpRates Q x z = -Q x x := by
    rw [← Finset.sum_erase_add univ _ (mem_univ x)]
    have hh := hQ.2 x
    rw [← Finset.sum_erase_add univ _ (mem_univ x)] at hh
    have he : ∑ z ∈ univ.erase x, jumpRates Q x z = ∑ z ∈ univ.erase x, Q x z :=
      Finset.sum_congr rfl fun z hz ↦ by simp [jumpRates, (Finset.ne_of_mem_erase hz).symm]
    rw [he, show jumpRates Q x x = 0 by simp [jumpRates], add_zero]
    linarith
  have hin : ∑ z, w z * jumpRates Q z x = ∑ z ∈ univ.erase x, w z * Q z x := by
    rw [← Finset.sum_erase_add univ _ (mem_univ x), show jumpRates Q x x = 0 by simp [jumpRates],
      mul_zero, add_zero]
    exact Finset.sum_congr rfl fun z hz ↦ by simp [jumpRates, Finset.ne_of_mem_erase hz]
  have hh := hstat x
  rw [hout, hin] at hh
  rw [← Finset.sum_erase_add univ _ (mem_univ x)]
  linarith

/-- The stationary existence theorem for a signed generator. -/
theorem exists_positive_signed_stationary [Nonempty V] (Q : V → V → ℝ)
    (hQ : IsGenerator Q) (hi : PathIrreducible (jumpRates Q)) :
    ∃ w : V → ℝ, (∀ x, 0 < w x) ∧ (∑ x, w x = 1) ∧ IsStationary w Q := by
  obtain ⟨w, hw, hsum, hs⟩ := exists_positive_rate_stationary (jumpRates Q) (jumpRates_nonneg Q hQ)
    (pathIrreducible_cut _ hi)
  exact ⟨w, hw, hsum, rateStationary_signed Q w hQ hs⟩

end KiwiLean.S0001.Cut

#print axioms KiwiLean.S0001.Cut.exists_positive_signed_stationary
