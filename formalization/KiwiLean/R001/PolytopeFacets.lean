import KiwiLean.R001.PolytopeProjection

/-! Irredundant rational halfspaces and their supporting hyperplanes. -/

namespace KiwiLean.R001

/-- A minimum-cardinality exact representation has a witness violating each
row while satisfying every other row. -/
theorem RationalHalfspaces.irredundant {J : Type*} [Fintype J]
    {S : Set (J → ℝ)} (hS : RationalHalfspaces S) :
    ∃ (m : ℕ) (A : Fin m → J → ℚ) (b : Fin m → ℚ),
      (∀ x, x ∈ S ↔ ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) ∧
      ∀ i, ∃ x : J → ℝ,
        (∀ k ≠ i, ∑ j, (A k j : ℝ) * x j ≤ (b k : ℝ)) ∧
          (b i : ℝ) < ∑ j, (A i j : ℝ) * x j := by
  classical
  obtain ⟨A,b,h⟩ := Nat.find_spec hS
  refine ⟨Nat.find hS,A,b,h,?_⟩
  intro i
  generalize hm : Nat.find hS = m at A b h i ⊢
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_contra! hfail
    have hr : ∀ x, x ∈ S ↔
        ∀ k : Fin n, ∑ j, (A (i.succAbove k) j : ℝ) * x j ≤ (b (i.succAbove k) : ℝ) := by
      intro x
      constructor
      · intro hx k
        exact (h x).mp hx _
      · intro hx
        refine (h x).mpr ?_
        have hOthers (k : Fin (n+1)) (hk : k ≠ i) :
            ∑ j, (A k j : ℝ) * x j ≤ (b k : ℝ) := by
          obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hk
          exact hx a
        intro k
        by_cases hk : k = i
        · exact hk ▸ hfail x hOthers
        · exact hOthers k hk
    have hmin := Nat.find_min' hS ⟨fun k ↦ A (i.succAbove k),fun k ↦ b (i.succAbove k),hr⟩
    omega

/-- The irredundancy witness and a strictly interior witness produce a point
tight on just one row. -/
theorem isolated_tight_point {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (i : I) (p q : E)
    (hp : ∀ j, a j p < b j) (hq : ∀ j ≠ i, a j q ≤ b j) (hqi : b i < a i q) :
    ∃ x, a i x = b i ∧ ∀ j ≠ i, a j x < b j := by
  let t := (b i - a i p) / (a i q - a i p)
  have hden : 0 < a i q - a i p := sub_pos.mpr ((hp i).trans hqi)
  have ht : 0 < t := div_pos (sub_pos.mpr (hp i)) hden
  have ht₁ : t < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨(1-t) • p + t • q, ?_, ?_⟩
  · have hs : t * (a i q - a i p) = b i - a i p := by
      exact (div_mul_cancel₀ _ hden.ne')
    simp only [map_add,map_smul,smul_eq_mul]
    linarith only [hs,mul_sub t (a i q) (a i p),sub_mul 1 t (a i p)]
  · intro j hj
    have h₁ := mul_lt_mul_of_pos_left (hp j) (sub_pos.mpr ht₁)
    have h₂ := mul_le_mul_of_nonneg_left (hq j hj) ht.le
    simp only [map_add,map_smul,smul_eq_mul]
    linarith only [h₁,h₂,sub_mul 1 t (b j)]

#print axioms RationalHalfspaces.irredundant
#print axioms isolated_tight_point
end KiwiLean.R001

namespace KiwiLean.R001

/-- A point tight only on row i makes its face span the entire supporting
hyperplane. The extrapolation argument needs topology only on the scalar line. -/
theorem affineSpan_tight_face {I E : Type*} [Finite I] [AddCommGroup E] [Module ℝ E]
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (i : I) (x : E)
    (ht : a i x = b i) (hs : ∀ j ≠ i, a j x < b j) :
    affineSpan ℝ {y : E | (∀ j, a j y ≤ b j) ∧ a i y = b i} =
      AffineSubspace.mk' x (a i).ker := by
  let F : Set E := {y | (∀ j, a j y ≤ b j) ∧ a i y = b i}
  change affineSpan ℝ F = _
  apply le_antisymm
  · apply affineSpan_le.mpr
    intro y hy
    rw [SetLike.mem_coe,AffineSubspace.mem_mk',LinearMap.mem_ker]
    simp only [vsub_eq_sub,map_sub]
    rw [hy.2,ht,sub_self]
  · intro y hy
    rw [AffineSubspace.mem_mk',LinearMap.mem_ker] at hy
    have hxF : x ∈ F := ⟨fun j ↦ by
      by_cases hj : j = i
      · rw [hj,ht]
      · exact (hs j hj).le, ht⟩
    let V : Set ℝ := ⋂ j : {j : I // j ≠ i},
      {t : ℝ | a j.val x + t * a j.val (y - x) < b j.val}
    have hV : IsOpen V := isOpen_iInter_of_finite fun j ↦ isOpen_lt
      (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
    have h0 : (0 : ℝ) ∈ V := Set.mem_iInter.mpr fun j ↦ by simpa using hs j.val j.property
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0)
    let t := ε/2
    have htp : 0 < t := half_pos hε
    have htV : t ∈ V := hball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos htp]
      exact half_lt_self hε)
    let q := x + t • (y - x)
    have hqT : a i q = b i := by
      change a i (y - x) = 0 at hy
      simp [q,hy,ht]
    have hqF : q ∈ F := ⟨fun j ↦ by
      by_cases hj : j = i
      · rw [hj,hqT]
      · have hb := Set.mem_iInter.mp htV (⟨j,hj⟩ : {j : I // j ≠ i})
        change a j x + t * a j (y - x) < b j at hb
        simpa [q] using hb.le, hqT⟩
    have hq := (affineSpan ℝ F).smul_vsub_vadd_mem t⁻¹
      (subset_affineSpan ℝ F hqF) (subset_affineSpan ℝ F hxF) (subset_affineSpan ℝ F hxF)
    have hq' : q - x = t • (y - x) := by
      dsimp [q]
      abel
    simpa [vsub_eq_sub,vadd_eq_add,hq',smul_smul,htp.ne',inv_mul_cancel₀] using hq

#print axioms affineSpan_tight_face
end KiwiLean.R001

namespace KiwiLean.R001

def halfspaceRow {J : Type*} [Fintype J] (a : J → ℚ) : (J → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : J, (a j : ℝ) • LinearMap.proj j

@[simp] theorem halfspaceRow_apply {J : Type*} [Fintype J] (a : J → ℚ) (x : J → ℝ) :
    halfspaceRow a x = ∑ j, (a j : ℝ) * x j := by
  simp [halfspaceRow,LinearMap.sum_apply,smul_eq_mul]

/-- Every retained halfspace of an irredundant full-dimensional description
cuts a nonempty face spanning that row's entire supporting hyperplane. -/
theorem RationalHalfspaces.spanning_faces {J : Type*} [Fintype J]
    {S : Set (J → ℝ)} (hS : RationalHalfspaces S) (hInt : (interior S).Nonempty) :
    ∃ (m : ℕ) (A : Fin m → J → ℚ) (b : Fin m → ℚ),
      (∀ y, y ∈ S ↔ ∀ i, ∑ j, (A i j : ℝ) * y j ≤ (b i : ℝ)) ∧
      ∀ i, ∃ x ∈ S, halfspaceRow (A i) ≠ 0 ∧ halfspaceRow (A i) x = (b i : ℝ) ∧
        affineSpan ℝ {y | y ∈ S ∧ halfspaceRow (A i) y = (b i : ℝ)} =
          AffineSubspace.mk' x (halfspaceRow (A i)).ker ∧
        (∀ j ≠ i, halfspaceRow (A j) x < (b j : ℝ)) := by
  obtain ⟨m,A,b,h,r⟩ := hS.irredundant
  obtain ⟨p,hp⟩ := hInt
  let a (i : Fin m) := halfspaceRow (A i)
  have he (y) : y ∈ S ↔ ∀ i, a i y ≤ (b i : ℝ) := by simpa [a] using h y
  have hpS := interior_subset hp
  have hs (i : Fin m) : a i p < (b i : ℝ) := by
    refine lt_of_le_of_ne ((he p).mp hpS i) ?_
    intro hEq
    obtain ⟨q,_,hq⟩ := r i
    have hq' : (b i : ℝ) < a i q := by simpa [a] using hq
    obtain ⟨U,hUS,hU,hpU⟩ := mem_interior.mp hp
    let l (t : ℝ) : J → ℝ := p + t • (q-p)
    have hl : Continuous l := continuous_pi fun j ↦
      continuous_const.add (continuous_id.mul continuous_const)
    have hzero : (0 : ℝ) ∈ l ⁻¹' U := by simpa [l] using hpU
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((hU.preimage hl).mem_nhds hzero)
    let t := ε/2
    have htp : 0 < t := half_pos hε
    have htU : l t ∈ U := hball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos htp]
      exact half_lt_self hε)
    have hle := (he _).mp (hUS htU) i
    change a i (p+t • (q-p)) ≤ (b i : ℝ) at hle
    rw [map_add,map_smul,smul_eq_mul,map_sub,hEq] at hle
    linarith only [hle,mul_pos htp (sub_pos.mpr hq')]
  refine ⟨m,A,b,h,?_⟩
  intro i
  obtain ⟨q,hq,hqi⟩ := r i
  have hq' (j) (hj : j ≠ i) : a j q ≤ (b j : ℝ) := by simpa [a] using hq j hj
  have hqi' : (b i : ℝ) < a i q := by simpa [a] using hqi
  obtain ⟨x,hx,hxS⟩ := isolated_tight_point a (fun j ↦ (b j : ℝ)) i p q hs hq' hqi'
  refine ⟨x,(he x).mpr ?_,?_,hx,?_,hxS⟩
  · intro j
    by_cases hj : j=i
    · rw [hj,hx]
    · exact (hxS j hj).le
  · intro hz
    have hz' : a i = 0 := hz
    have hs' := hs i
    rw [hz',LinearMap.zero_apply] at hs' hqi'
    linarith
  · have hh := affineSpan_tight_face a (fun j ↦ (b j : ℝ)) i x hx hxS
    simpa only [← he] using hh

#print axioms RationalHalfspaces.spanning_faces
end KiwiLean.R001
