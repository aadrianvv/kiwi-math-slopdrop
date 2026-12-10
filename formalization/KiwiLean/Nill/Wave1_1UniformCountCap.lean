import KiwiLean.Nill.Wave1_1NormalizedVolume

open Set MeasureTheory
open scoped Pointwise InnerProductSpace
namespace KiwiLean.Wave1_1

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem count_dilation_mul_ge [Finite I] (A : Module.Basis I ℝ E) {P : Set E} (hP : IsCompact P)
    (m n : ℕ) (hm : 0 < m) :
    latticePointCount A ((n:ℝ) • P) ≤ latticePointCount A (((m*n : ℕ):ℝ) • P) := by
  let L := Submodule.span ℤ (range A)
  let S : Set L := {x | (x:E) ∈ (n:ℝ) • P}
  let T : Set L := {x | (x:E) ∈ (((m*n:ℕ):ℝ)) • P}
  have hT : T.Finite := finite_lattice_points_of_bounded A
    (hP.image (continuous_const_smul _)).isBounded
  have : Finite T := hT.to_subtype
  let φ (x : S) : T := by
    refine ⟨m • x.val,?_⟩
    obtain ⟨y,hy,he⟩ := x.property
    change (n:ℝ) • y = (x.val:E) at he
    refine ⟨y,hy,?_⟩
    change ((m*n:ℕ):ℝ) • y = m • (x.val:E)
    rw [Nat.cast_mul,← smul_smul,he,Nat.cast_smul_eq_nsmul]
  have hinj : Function.Injective φ := by
    intro x y he
    have H := congrArg (fun z : T => (z.val:E)) he
    change m • (x.val:E) = m • (y.val:E) at H
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ] at H
    have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    exact Subtype.ext (Subtype.ext ((smul_right_injective E h) H))
  change Nat.card S ≤ Nat.card T
  exact Nat.card_le_card_of_injective φ hinj

/-- Dimension-only lattice count cap at all fixed small dilations, with
no large-width premise. A fixed integral dilation upgrades unit width
to the regime where the uniform counting estimate applies. -/
theorem width_independent_small_count_cap [Fintype I] [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (b : OrthonormalBasis I ℝ E) (D : ℕ) :
    ∃ C > (0:ℝ), ∀ {J : Type*} [Fintype J] [Nonempty J] (A : Module.Basis I ℝ E) (v : J → E),
      (∀ i, v i ∈ Submodule.span ℤ (range A)) →
      vectorSpan ℝ (convexHull ℝ (range v)) = ⊤ →
      ∀ n ≤ D, (latticePointCount A ((n:ℝ) • convexHull ℝ (range v)) : ℝ) ≤
        C * relativeLatticeVolume A (convexHull ℝ (range v)) := by
  classical
  let d := Module.finrank ℝ E
  let K := polytopeCountConstant (Fintype.card I) d
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 K)
  have hm0 : 0 < m := by
    have H := (le_max_left 1 K).trans_lt hm
    exact_mod_cast (show 0 < (m:ℝ) by linarith)
  let C := (1+2^d : ℝ)*((m:ℝ)*(D+1))^d
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro J _ _ A v hA hspan n hn
  let P := convexHull ℝ (range v)
  let V := relativeLatticeVolume A P
  have hV : 0 < V := relativeLatticeVolume_pos A v hspan
  have hP : IsCompact P := (finite_range v).isCompact_convexHull ℝ
  have hw := integral_full_hull_has_unit_width A v hA hspan
  have cap (k : ℕ) (hk : 0 < k) (hD : k ≤ D+1) :
      (latticePointCount A (((m*k:ℕ):ℝ) • P) : ℝ) ≤ C*V := by
    let t := m*k
    have ht : 0 < t := Nat.mul_pos hm0 hk
    have htr : 0 < (t:ℝ) := by exact_mod_cast ht
    have hm' : m ≤ t := by exact Nat.le_mul_of_pos_right m hk
    have hmt : (m:ℝ) ≤ t := by exact_mod_cast hm'
    have hK : K ≤ (t:ℝ) := ((le_max_right _ _).trans hm.le).trans hmt
    have H := actual_width_count_dilate b A v hspan (w := 1) (by norm_num) hw t ht (by simpa using hK)
    simp only [mul_one] at H
    change |(latticePointCount A ((t:ℝ) • P):ℝ) / ((t:ℝ)^d*V) - 1| ≤ 2^d*(K/(t:ℝ)) at H
    have H₁ := (abs_le.mp H).2
    have H₂ : (2:ℝ)^d*(K/(t:ℝ)) ≤ 2^d := by
      exact (mul_le_mul_of_nonneg_left ((div_le_one htr).mpr hK) (by positivity)).trans_eq (mul_one _)
    have hden : 0 < (t:ℝ)^d*V := by positivity
    have h₃ : (latticePointCount A ((t:ℝ) • P) : ℝ) ≤ (1+(2:ℝ)^d)*((t:ℝ)^d*V) :=
      (div_le_iff₀ hden).mp (by linarith)
    have htd : (t:ℝ) ≤ (m:ℝ)*(D+1) := by
      dsimp [t]
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by positivity)
    apply h₃.trans
    dsimp [C]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ htr.le htd _) hV.le) (by positivity)
  by_cases hz : n=0
  · subst n
    have hnp : P.Nonempty := (range_nonempty v).mono (subset_convexHull ℝ _)
    have hzero : latticePointCount A ((0:ℝ) • P) = 1 := by
      rw [zero_smul_set hnp]
      let U := {x : Submodule.span ℤ (range A) // (x:E) ∈ ({0} : Set E)}
      have : Unique U := ⟨⟨⟨0,rfl⟩⟩,fun x => Subtype.ext (Subtype.ext x.property)⟩
      change Nat.card U = 1
      simp
    let j := Classical.choice (inferInstance : Nonempty J)
    let X := {x : Submodule.span ℤ (range A) // (x:E) ∈ (m:ℝ) • P}
    have hfX : Finite X := (finite_lattice_points_of_bounded A
      (hP.image (continuous_const_smul (m:ℝ))).isBounded).to_subtype
    have hzL : (m:ℝ) • v j ∈ Submodule.span ℤ (range A) := by
      rw [Nat.cast_smul_eq_nsmul]
      exact (Submodule.span ℤ (range A)).nsmul_mem (hA j) m
    have : Nonempty X := ⟨⟨⟨(m:ℝ) • v j,hzL⟩,⟨v j,subset_convexHull ℝ _ ⟨j,rfl⟩,rfl⟩⟩⟩
    have Hm : 1 ≤ latticePointCount A ((m:ℝ) • P) := by
      change 1 ≤ Nat.card X
      exact Nat.card_pos
    have H' := cap 1 zero_lt_one (by omega)
    change (latticePointCount A (((0:ℕ):ℝ) • P) : ℝ) ≤ C*V
    rw [Nat.cast_zero,hzero,Nat.cast_one]
    exact (show (1:ℝ) ≤ (latticePointCount A ((m:ℝ) • P) : ℝ) by exact_mod_cast Hm).trans
      (by simpa only [mul_one] using H')
  · have H := count_dilation_mul_ge A hP m n hm0
    exact (show (latticePointCount A ((n:ℝ) • P) : ℝ) ≤ (latticePointCount A (((m*n:ℕ):ℝ) • P) : ℝ) by exact_mod_cast H).trans
      (cap n (Nat.pos_of_ne_zero hz) (by omega))

#print axioms width_independent_small_count_cap
end KiwiLean.Wave1_1
