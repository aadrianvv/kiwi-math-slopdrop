import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! Pointwise Fourier–Motzkin elimination for finite rational inequalities. -/
namespace KiwiLean.R001

/-- Eliminate a single real variable using the inequalities between each
lower and each upper bound. Zero coefficients give the unchanged constraints. -/
theorem fourier_motzkin_step {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) :
    (∃ t : ℝ, ∀ i, a i * t ≤ b i) ↔
      (∀ i, a i = 0 → 0 ≤ b i) ∧
      (∀ i j, a i < 0 → 0 < a j → a j * b i ≥ a i * b j) := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i hi ↦ by simpa [hi] using ht i, ?_⟩
    intro i j hi hj
    have hl := (div_le_iff_of_neg hi).2 (by simpa [mul_comm] using ht i)
    have hu := (le_div_iff₀ hj).2 (by simpa [mul_comm] using ht j)
    have h' := (div_le_iff_of_neg hi).1 (show b i / a i ≤ b j / a j from hl.trans hu)
    calc
      a i * b j = (b j / a j * a i) * a j := by field_simp
      _ ≤ b i * a j := mul_le_mul_of_nonneg_right h' hj.le
      _ = a j * b i := mul_comm _ _
  · rintro ⟨hz, hp⟩
    let l := (Finset.univ.filter fun i ↦ a i < 0).image fun i ↦ b i / a i
    let u := (Finset.univ.filter fun i ↦ 0 < a i).image fun i ↦ b i / a i
    have hl (i : ι) (hi : a i < 0) : b i / a i ∈ l := by
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have hu (i : ι) (hi : 0 < a i) : b i / a i ∈ u := by
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have hcross (x) (hx : x ∈ l) (y) (hy : y ∈ u) : x ≤ y := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      apply (div_le_iff_of_neg hi').2
      have hc : a i * b j ≤ b i * a j := by simpa [mul_comm] using hp i j hi' hj'
      suffices hh : (b j / a j * a i) * a j ≤ b i * a j by
        by_contra hn
        exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hj')
      calc
        (b j / a j * a i) * a j = a i * b j := by field_simp
        _ ≤ b i * a j := hc
    have assemble (t : ℝ) (hlt : ∀ x ∈ l, x ≤ t) (htu : ∀ y ∈ u, t ≤ y) :
        ∀ i, a i * t ≤ b i := by
      intro i
      rcases lt_trichotomy (a i) 0 with hi | hi | hi
      · simpa [mul_comm] using (div_le_iff_of_neg hi).1 (hlt _ (hl i hi))
      · simpa [hi] using hz i hi
      · simpa [mul_comm] using (le_div_iff₀ hi).1 (htu _ (hu i hi))
    by_cases hL : l.Nonempty
    · exact ⟨l.max' hL, assemble _ (fun x hx ↦ Finset.le_max' l x hx)
        (fun y hy ↦ hcross _ (Finset.max'_mem l hL) y hy)⟩
    · by_cases hU : u.Nonempty
      · exact ⟨u.min' hU, assemble _ (fun x hx ↦ (hL ⟨x,hx⟩).elim)
          (fun y hy ↦ Finset.min'_le u y hy)⟩
      · exact ⟨0, assemble _ (fun x hx ↦ (hL ⟨x,hx⟩).elim)
          (fun y hy ↦ (hU ⟨y,hy⟩).elim)⟩

#print axioms fourier_motzkin_step
end KiwiLean.R001


namespace KiwiLean.R001

/-- A real finite halfspace representation with rational coefficients. -/
def RationalHalfspaces {J : Type*} [Fintype J] (S : Set (J → ℝ)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → J → ℚ) (b : Fin m → ℚ),
    ∀ x, x ∈ S ↔ ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)

/-- The projection of a rational halfspace system along one coordinate is
again a rational halfspace system, with exact real membership. -/
theorem RationalHalfspaces.project {J : Type*} [Fintype J]
    {S : Set (Option J → ℝ)} (hS : RationalHalfspaces S) :
    RationalHalfspaces {x : J → ℝ | ∃ t : ℝ, (fun o ↦ o.elim t x) ∈ S} := by
  classical
  obtain ⟨m, A, b, h⟩ := hS
  let a (i : Fin m) := A i none
  let v (i : Fin m) (j : J) := A i (some j)
  let Z := {i : Fin m // a i = 0}
  let L := {i : Fin m // a i < 0}
  let U := {i : Fin m // 0 < a i}
  let I := Z ⊕ (L × U)
  let r : I → J → ℚ
    | .inl i => v i.val
    | .inr (i,j) => fun k ↦ a j.val * v i.val k - a i.val * v j.val k
  let c : I → ℚ
    | .inl i => b i.val
    | .inr (i,j) => a j.val * b i.val - a i.val * b j.val
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i ↦ r (e.symm i), fun i ↦ c (e.symm i), ?_⟩
  intro x
  let V (i : Fin m) : ℝ := ∑ j, (v i j : ℝ) * x j
  have hw (i : Fin m) (t : ℝ) :
      (∑ j, (A i j : ℝ) * (j.elim t x)) = V i + (a i : ℝ) * t := by
    rw [Fintype.sum_option]
    simp [V,v,a,add_comm]
  have hrow (i j : Fin m) :
      (∑ k, ((a j * v i k - a i * v j k : ℚ) : ℝ) * x k) =
        (a j : ℝ) * V i - (a i : ℝ) * V j := by
    simp only [Rat.cast_sub,Rat.cast_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
      Finset.mul_sum,V]
  have he :
      (∀ i, ∑ k, (r (e.symm i) k : ℝ) * x k ≤ (c (e.symm i) : ℝ)) ↔
      (∀ i : I, ∑ k, (r i k : ℝ) * x k ≤ (c i : ℝ)) := by
    constructor
    · intro hi i
      simpa only [e.symm_apply_apply] using hi (e i)
    · intro hi i
      exact hi (e.symm i)
  change (∃ t : ℝ, (fun o ↦ o.elim t x) ∈ S) ↔ _
  rw [he]
  simp only [h,hw,← le_sub_iff_add_le']
  rw [fourier_motzkin_step]
  constructor
  · rintro ⟨hz, hp⟩ (i | ⟨i,j⟩)
    · change V i.val ≤ (b i.val : ℝ)
      exact sub_nonneg.mp (hz _ (by exact_mod_cast i.property))
    · change (∑ k, ((a j.val * v i.val k - a i.val * v j.val k : ℚ) : ℝ) * x k)
        ≤ ((a j.val * b i.val - a i.val * b j.val : ℚ) : ℝ)
      rw [hrow, Rat.cast_sub, Rat.cast_mul, Rat.cast_mul]
      have h := hp i.val j.val (by exact_mod_cast i.property) (by exact_mod_cast j.property)
      linarith only [h, mul_sub (a j.val : ℝ) (b i.val : ℝ) (V i.val),
        mul_sub (a i.val : ℝ) (b j.val : ℝ) (V j.val)]
  · intro hI
    constructor
    · intro i hi
      have hh := hI (.inl ⟨i, by exact_mod_cast hi⟩)
      change V i ≤ (b i : ℝ) at hh
      exact sub_nonneg.mpr hh
    · intro i j hi hj
      have hh := hI (.inr (⟨i, by exact_mod_cast hi⟩,⟨j, by exact_mod_cast hj⟩))
      change (∑ k, ((a j * v i k - a i * v j k : ℚ) : ℝ) * x k)
          ≤ ((a j * b i - a i * b j : ℚ) : ℝ) at hh
      rw [hrow,Rat.cast_sub,Rat.cast_mul,Rat.cast_mul] at hh
      linarith only [hh, mul_sub (a j : ℝ) (b i : ℝ) (V i),
        mul_sub (a i : ℝ) (b j : ℝ) (V j)]

#print axioms RationalHalfspaces.project
end KiwiLean.R001

namespace KiwiLean.R001

theorem RationalHalfspaces.reindex {J K : Type*} [Fintype J] [Fintype K]
    (e : J ≃ K) {S : Set (J → ℝ)} (hS : RationalHalfspaces S) :
    RationalHalfspaces {x : K → ℝ | (x ∘ e) ∈ S} := by
  obtain ⟨m,A,b,h⟩ := hS
  refine ⟨m,fun i k ↦ A i (e.symm k),b,?_⟩
  intro x
  change x ∘ e ∈ S ↔ _
  rw [h]
  have hm (i : Fin m) :
      (∑ j, (A i j : ℝ) * (x ∘ e) j) =
        ∑ k, (A i (e.symm k) : ℝ) * x k := by
    apply Fintype.sum_equiv e
    intro j
    simp
  simp only [hm]

/-- Project any finite number of auxiliary coordinates. -/
theorem RationalHalfspaces.project_fin {J : Type*} [Fintype J]
    (n : ℕ) {S : Set (J ⊕ Fin n → ℝ)} (hS : RationalHalfspaces S) :
    RationalHalfspaces {x : J → ℝ | ∃ y : Fin n → ℝ, Sum.elim x y ∈ S} := by
  classical
  induction n with
  | zero =>
    let e : J ⊕ Fin 0 ≃ J :=
      { toFun := Sum.elim id Fin.elim0
        invFun := Sum.inl
        left_inv := by
          rintro (j | i)
          · rfl
          · exact Fin.elim0 i
        right_inv := fun _ ↦ rfl }
    convert hS.reindex e using 1
    ext x
    change (∃ y : Fin 0 → ℝ, Sum.elim x y ∈ S) ↔ x ∘ e ∈ S
    have hh (y : Fin 0 → ℝ) : Sum.elim x y = x ∘ e := by
      funext a
      rcases a with j | i
      · rfl
      · exact Fin.elim0 i
    simp only [hh, exists_const]
  | succ n ih =>
    let inv : Option (J ⊕ Fin n) → J ⊕ Fin (n+1)
      | none => .inr ((finSuccEquiv n).symm none)
      | some (.inl j) => .inl j
      | some (.inr i) => .inr ((finSuccEquiv n).symm (some i))
    let e : J ⊕ Fin (n+1) ≃ Option (J ⊕ Fin n) :=
      { toFun := Sum.elim (fun j ↦ some (.inl j))
          (fun i ↦ ((finSuccEquiv n) i).map Sum.inr)
        invFun := inv
        left_inv := by
          rintro (j | i)
          · rfl
          · change inv ((finSuccEquiv n i).map Sum.inr) = _
            cases h : finSuccEquiv n i with
            | none =>
              change Sum.inr ((finSuccEquiv n).symm none) = Sum.inr i
              rw [← h,Equiv.symm_apply_apply]
            | some j =>
              change Sum.inr ((finSuccEquiv n).symm (some j)) = Sum.inr i
              rw [← h,Equiv.symm_apply_apply]
        right_inv := by
          rintro (_ | (j | i)) <;> simp [inv] }
    have hT := ih (hS.reindex e).project
    convert hT using 1
    ext x
    change (∃ y : Fin (n+1) → ℝ, Sum.elim x y ∈ S) ↔
      (∃ z : Fin n → ℝ, ∃ t : ℝ, (fun o ↦ o.elim t (Sum.elim x z)) ∘ e ∈ S)
    have hfun (z : Fin n → ℝ) (t : ℝ) :
        (fun o : Option (J ⊕ Fin n) ↦ o.elim t (Sum.elim x z)) ∘ e =
          Sum.elim x (fun i ↦ (finSuccEquiv n i).elim t z) := by
      funext a
      rcases a with j | i
      · rfl
      · cases h : finSuccEquiv n i <;> simp [e,h]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨fun i ↦ y ((finSuccEquiv n).symm (some i)),
        y ((finSuccEquiv n).symm none),?_⟩
      rw [hfun]
      convert hy using 2
      funext i
      cases h : finSuccEquiv n i with
      | none =>
        change y ((finSuccEquiv n).symm none) = _
        rw [← h,Equiv.symm_apply_apply]
      | some j =>
        change y ((finSuccEquiv n).symm (some j)) = _
        rw [← h,Equiv.symm_apply_apply]
    · rintro ⟨z,t,hzt⟩
      rw [hfun] at hzt
      exact ⟨_,hzt⟩

#print axioms RationalHalfspaces.project_fin
end KiwiLean.R001

namespace KiwiLean.R001

private theorem halfspaces_of_rows {J I : Type*} [Fintype J] [Fintype I]
    (A : I → J → ℚ) (b : I → ℚ) :
    RationalHalfspaces {x : J → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} := by
  let e := Fintype.equivFin I
  refine ⟨_, fun i ↦ A (e.symm i),fun i ↦ b (e.symm i),?_⟩
  intro x
  constructor
  · intro hx i
    exact hx (e.symm i)
  · intro hx i
    simpa only [e.symm_apply_apply] using hx (e i)

private theorem mem_hull_range_iff_weights {J : Type*} [Fintype J] (n : ℕ)
    (v : Fin n → J → ℝ) (x : J → ℝ) :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ j, (∑ i, w i * v i j) = x j := by
  classical
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s,w,hw,hOne,hx⟩ := hx
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hOne 0,
      Finset.weightedVSubOfPoint_apply] at hx
    simp only [vsub_eq_sub,sub_zero,vadd_eq_add,add_zero] at hx
    let W (i : Fin n) : ℝ := if i ∈ s then w i else 0
    refine ⟨W,fun i ↦ ?_,?_,?_⟩
    · by_cases hi : i ∈ s <;> simp [W,hi,hw]
    · simpa only [W,Finset.sum_ite_mem,Finset.univ_inter] using hOne
    · intro j
      have hh := congrFun hx j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
      simpa only [W,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter] using hh
  · rintro ⟨w,hn,hs,hx⟩
    exact mem_convexHull_of_exists_fintype w v hn hs (fun i ↦ Set.mem_range_self i)
      (by ext j; simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hx j)

/-- Every finite rational vertex hull has an exact real rational halfspace
description. This statement does not require full dimension. -/
theorem rationalHull_hasHalfspaces {J : Type*} [Fintype J] (n : ℕ)
    (v : Fin n → J → ℚ) :
    RationalHalfspaces (convexHull ℝ (Set.range fun i j ↦ (v i j : ℝ))) := by
  classical
  let I := Fin n ⊕ (Bool ⊕ (Bool × J))
  let sgn (b : Bool) : ℚ := if b then 1 else -1
  let A : I → J ⊕ Fin n → ℚ
    | .inl i => Sum.elim (fun _ ↦ 0) (fun k ↦ if k=i then -1 else 0)
    | .inr (.inl b) => Sum.elim (fun _ ↦ 0) (fun _ ↦ sgn b)
    | .inr (.inr (b,j)) => Sum.elim (fun k ↦ if k=j then -sgn b else 0)
      (fun i ↦ sgn b * v i j)
  let c : I → ℚ
    | .inr (.inl b) => sgn b
    | _ => 0
  have H := (halfspaces_of_rows A c).project_fin n
  convert H using 1
  ext x
  rw [mem_hull_range_iff_weights]
  change (∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ∀ j, (∑ i, w i * (v i j : ℝ)) = x j) ↔
    (∃ w : Fin n → ℝ, ∀ i, ∑ k, (A i k : ℝ) * Sum.elim x w k ≤ (c i : ℝ))
  have hL (w : Fin n → ℝ) (i : Fin n) :
      ∑ k, (A (.inl i) k : ℝ) * Sum.elim x w k = -w i := by
    rw [Fintype.sum_sum_type]
    simp [A,apply_ite,ite_mul,Finset.sum_ite_eq']
  have hM (w : Fin n → ℝ) (b : Bool) :
      ∑ k, (A (.inr (.inl b)) k : ℝ) * Sum.elim x w k = (sgn b : ℝ) * ∑ i,w i := by
    rw [Fintype.sum_sum_type,Finset.mul_sum]
    simp [A]
  have hR (w : Fin n → ℝ) (b : Bool) (j : J) :
      ∑ k, (A (.inr (.inr (b,j))) k : ℝ) * Sum.elim x w k =
        (sgn b : ℝ) * ((∑ i,w i * (v i j : ℝ)) - x j) := by
    rw [Fintype.sum_sum_type,mul_sub,Finset.mul_sum]
    simp only [A,Sum.elim_inl,Sum.elim_inr,apply_ite,Rat.cast_neg,Rat.cast_zero,
      ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Rat.cast_mul]
    rw [sub_eq_neg_add,neg_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · rintro ⟨w,hn,hs,hh⟩
    refine ⟨w,?_⟩
    rintro (i | (b | ⟨b,j⟩))
    · rw [hL]
      simpa [c] using hn i
    · simp [hM,hs,c]
    · simp [hR,hh,c]
  · rintro ⟨w,hw⟩
    refine ⟨w,?_,?_,?_⟩
    · intro i
      simpa [hL,c] using hw (.inl i)
    · apply le_antisymm
      · simpa [hM,c,sgn] using hw (.inr (.inl true))
      · simpa [hM,c,sgn] using hw (.inr (.inl false))
    · intro j
      apply le_antisymm
      · simpa [hR,c,sgn] using hw (.inr (.inr (true,j)))
      · simpa [hR,c,sgn] using hw (.inr (.inr (false,j)))

#print axioms rationalHull_hasHalfspaces
end KiwiLean.R001
