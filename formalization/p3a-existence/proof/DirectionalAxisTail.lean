import DirectionalTailDenominator
import DirectionProjectionMoment

namespace KiwiLean.P3a
open scoped BigOperators Classical

noncomputable def orthantAxis {σ : Type*} (r : σ) (t : ℕ) : σ→ℕ :=
  fun i => if i=r then t else 0

theorem orthantAxis_allowed {σ : Type*} (a v : σ→ℕ) (r : σ) (hr : 0<v r)
    (t : ℕ) : rayAllowed a v (orthantAxis r t) := by
  intro i hi
  by_cases h : i=r
  · subst i
    omega
  · simp [orthantAxis,h]

theorem orthantAxis_start_formula {σ : Type*} [Fintype σ] (a v : σ→ℕ)
    (r : σ) (hr : 0<v r) (t : ℕ) (ht : a r≤t) :
    (orthantRayStart a v (orthantAxis r t) (orthantAxis_allowed a v r hr t):ℤ)=
      -(((a r:ℤ)-(t:ℤ))/(v r:ℤ)) := by
  let L := -(((a r:ℤ)-(t:ℤ))/(v r:ℤ))
  have hL : 0≤L := by
    change 0 ≤ -_
    have h : (a r:ℤ)-(t:ℤ)≤0 := by omega
    have H := Int.ediv_nonpos_of_nonpos_of_neg h (show (0:ℤ)<v r by exact_mod_cast hr)
    omega
  have H (k : ℕ) : orthantAxis r t≤a+k • v ↔ L≤(k:ℤ) := by
    have hp : (0:ℤ)<v r := by exact_mod_cast hr
    rw [show L≤(k:ℤ) ↔ 0≤(v r:ℤ)*k+((a r:ℤ)-(t:ℤ)) from
      (affine_constraint_up (v r) ((a r:ℤ)-(t:ℤ)) k hp).symm]
    constructor
    · intro h
      have hh := h r
      change orthantAxis r t r ≤ a r+k*v r at hh
      simp only [orthantAxis,ite_true] at hh
      have H : (t:ℤ)≤(a r:ℤ)+(k:ℤ)*(v r:ℤ) := by exact_mod_cast hh
      linarith only [H,show (k:ℤ)*(v r:ℤ)=(v r:ℤ)*(k:ℤ) by ring]
    · intro h i
      by_cases hh : i=r
      · subst i
        have H : (t:ℤ)≤(a r:ℤ)+(k:ℤ)*(v r:ℤ) := by
          linarith only [h,show (k:ℤ)*(v r:ℤ)=(v r:ℤ)*(k:ℤ) by ring]
        change orthantAxis r t r ≤ a r+k*v r
        simp only [orthantAxis,ite_true]
        exact_mod_cast H
      · simp [orthantAxis,hh]
  have h₁ := (H (orthantRayStart a v (orthantAxis r t) (orthantAxis_allowed a v r hr t))).mp
    ((orthantRayStart_iff a v _ (orthantAxis_allowed a v r hr t) _).mpr le_rfl)
  have h₂ : orthantRayStart a v (orthantAxis r t) (orthantAxis_allowed a v r hr t)≤L.toNat :=
    (orthantRayStart_iff a v _ _ _).mp ((H _).mpr (by rw [Int.toNat_of_nonneg hL]))
  have h₂' : (orthantRayStart a v (orthantAxis r t) (orthantAxis_allowed a v r hr t):ℤ)≤L := by
    rw [←Int.toNat_of_nonneg hL]
    exact_mod_cast h₂
  change _=L
  exact le_antisymm h₂' h₁

theorem axis_direction_tail_formula {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (r : σ) (hr : 0<u r) (m : ℕ) (hm : 0<m)
    (P : MvPolynomial σ ℤ) (hP : directionProjectionRing u r P=0) (t : ℕ)
    (hte : ∀ a∈P.support,a r≤t) :
    directionalOrthantTail m u P (orthantAxis r t)=
      -∑ a∈P.support,(P.coeff a:ℚ)*((a r:ℚ)/(m*u r:ℕ)+
        (-(((a r:ℤ)-(t:ℤ))/((m*u r:ℕ):ℤ)):ℤ)) := by
  classical
  let v : σ→ℕ := ⇑(m • u)
  have hv : 0<v r := Nat.mul_pos hm hr
  have hvpos : 0<latticeGrade v :=
    hv.trans_le
      (Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ r))
  have hFilter : P.support.filter (fun a : σ→₀ℕ => rayAllowed (⇑a) v (orthantAxis r t))=P.support :=
    Finset.filter_eq_self.mpr (fun a _ => orthantAxis_allowed (⇑a) v r hv t)
  unfold directionalOrthantTail orthantRayPacketMass
  change -((∑ a∈P.support.filter (fun a : σ→₀ℕ => rayAllowed (⇑a) v (orthantAxis r t)),_ : ℤ):ℚ)/(latticeGrade v:ℚ) = _
  rw [hFilter]
  have H (a : σ→₀ℕ) (ha : a∈P.support) :
      (rayFirstGrade (⇑a) v (orthantAxis r t):ℤ)=(latticeGrade (⇑a):ℤ)+
        (-(((a r:ℤ)-(t:ℤ))/((m*u r:ℕ):ℤ)))*(latticeGrade v:ℤ) := by
    rw [rayFirstGrade,dite_eq_left (orthantAxis_allowed (⇑a) v r hv t),latticeGrade_add,latticeGrade_nsmul,
      Nat.cast_add,Nat.cast_mul]
    rw [orthantAxis_start_formula (⇑a) v r hv t (hte a ha)]
    rfl
  rw [Finset.sum_congr rfl (fun a ha => congrArg (P.coeff a * ·) (H a ha))]
  have e : (latticeGrade v:ℚ)=(m:ℚ)*(latticeGrade (⇑u):ℚ) := by
    have h : v=m • (⇑u : σ→ℕ) := rfl
    rw [h,latticeGrade_nsmul,Nat.cast_mul]
  let A : ℚ := ∑ a∈P.support,(P.coeff a:ℚ)*(latticeGrade (⇑a):ℚ)
  let B : ℚ := ∑ a∈P.support,(P.coeff a:ℚ)*(a r:ℚ)
  let K (a : σ→₀ℕ) : ℚ := ((-(((a r:ℤ)-(t:ℤ))/((m*u r:ℕ):ℤ)):ℤ):ℚ)
  let Z := ∑ a∈P.support,(P.coeff a:ℚ)*K a
  have hg := congrArg (Int.castRingHom ℚ) (zero_projection_grade_moment u r P hP)
  have he : (u r:ℚ)*A = (latticeGrade (⇑u):ℚ)*B := by
    simpa [A,B] using hg
  have h1 : (latticeGrade v:ℚ)≠0 := by exact_mod_cast hvpos.ne'
  have h2 : ((m*u r:ℕ):ℚ)≠0 := by exact_mod_cast (Nat.mul_pos hm hr).ne'
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_natCast]
  change -(∑ a∈P.support,(P.coeff a:ℚ)*((latticeGrade (⇑a):ℚ)+K a*(latticeGrade v:ℚ)))/
      (latticeGrade v:ℚ) = -∑ a∈P.support,(P.coeff a:ℚ)*((a r:ℚ)/(m*u r:ℕ)+K a)
  have hL : (∑ a∈P.support,(P.coeff a:ℚ)*((latticeGrade (⇑a):ℚ)+K a*(latticeGrade v:ℚ))) =
        A+Z*(latticeGrade v:ℚ) := by
    simp only [A,Z,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  have hR : (∑ a∈P.support,(P.coeff a:ℚ)*((a r:ℚ)/(m*u r:ℕ)+K a)) =
        B/((m*u r:ℕ):ℚ)+Z := by
    simp only [B,Z,mul_add,Finset.sum_add_distrib,Finset.sum_div,mul_div_assoc]
  rw [hL,hR]
  field_simp [h1,h2]
  rw [e,Nat.cast_mul]
  linear_combination -(m:ℚ)*he

#print axioms axis_direction_tail_formula
end KiwiLean.P3a
