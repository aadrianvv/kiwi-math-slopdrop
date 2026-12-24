import KiwiLean.R007.PrefixReserve

/-! # Exact-size to low-array transfer, uniform in every observed event -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal Classical Topology

def selected (n : ℕ) (H : DurfeeCode → Prop) : Set DurfeeCode := {u | H u ∧ u.area = n}
def fraction (n : ℕ) (H : DurfeeCode → Prop) :=
  (∑ u : atArea n, yes (H u.val)) / partCount n

theorem selected_mass (q : Tilt) (n : ℕ) (H : DurfeeCode → Prop) :
    (boltzLaw q).real (selected n H) = fraction n H * (boltzLaw q).real (atArea n) := by
  let S := (univ : Finset (atArea n)).filter (fun u => H u.val)
  let A := S.image Subtype.val
  have he : (A : Set DurfeeCode) = selected n H := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact ⟨(mem_filter.mp hu).2,u.property⟩
    · intro hx
      exact mem_image.mpr ⟨⟨x,hx.2⟩,mem_filter.mpr ⟨mem_univ _,hx.1⟩,rfl⟩
  have hc : (A.card:ℝ) = ∑ u : atArea n, yes (H u.val) := by
    rw [show A.card = S.card from card_image_of_injective _ Subtype.val_injective]
    simp [S,yes]
  have hu := finite_constant_atoms (boltzLaw q)
      ((ENNReal.ofReal (normalizer q))⁻¹ * ENNReal.ofReal ((q:ℝ)^n)) A (fun u hu => by
        have h : u ∈ selected n H := he ▸ (show u ∈ (A : Set DurfeeCode) from hu)
        rw [boltz_singleton,h.2])
  rw [he] at hu
  rw [area_count,measureReal_def,hu,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (KiwiLean.R007.normalizer_pos _).le,
    ENNReal.toReal_ofReal (pow_pos q.property.1 _).le,hc,fraction,← mul_assoc _ (partCount n),
    div_mul_cancel₀ _ (partCount_pos n).ne']

theorem side_transfer (q : Tilt) (n : ℕ) (H : DurfeeCode → Prop) (B : ℝ)
    (hB : ∀ d, (pairLaw q d).real {v | H ⟨d,v⟩ ∧ sizeOfArrays d v = n} ≤ B) :
    (boltzLaw q).real (selected n H) ≤ B := by
  let E := selected n H
  let F (d : ℕ) := {v | H ⟨d,v⟩ ∧ sizeOfArrays d v = n}
  have Z (d : ℕ) : atSide q d E = (pairLaw q d) (F d) := by
    rw [atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete];rfl
  have ht (d : ℕ) : ENNReal.ofReal (sideWeight q d)*(atSide q d E) ≠ ∞ := by
    rw [Z];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have he : (boltzLaw q).real E = ∑' d : ℕ, (sideLaw q).real {d} * (pairLaw q d).real (F d) := by
    change (boltzLaw q E).toReal = _
    rw [boltzLaw,Measure.smul_apply,smul_eq_mul,boltzWeight,Measure.sum_apply _ MeasurableSet.of_discrete]
    simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (KiwiLean.R007.normalizer_pos _).le]
    rw [ENNReal.tsum_toReal_eq ht,←tsum_mul_left]
    apply tsum_congr;intro d
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sideWeight_pos _ _).le,Z,sideLaw_atom]
    change _ = _*((pairLaw q d) (F d)).toReal
    ring
  have hs : HasSum (fun d => (sideLaw q).real {d}) 1 := by
    simp_rw [sideLaw_atom]
    have h := (sideWeight_summable q).hasSum.div_const (normalizer q)
    simpa only [show (∑' d, sideWeight q d) / normalizer q = 1 from
      div_self (KiwiLean.R007.normalizer_pos q).ne'] using h
  have hj : Summable (fun d => (sideLaw q).real {d} * (pairLaw q d).real (F d)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ => mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) hs.summable
  rw [he]
  apply (hj.tsum_le_tsum (fun d => mul_le_mul_of_nonneg_left (hB d) measureReal_nonneg)
    (hs.summable.mul_right B)).trans_eq
  rw [tsum_mul_right,hs.tsum_eq,one_mul]

def shortCost (n : ℕ) := originalScale n * exp (-(continuumArea b/4)*temperature n)

theorem low_array_transfer :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ sideCut * temperature n / 2 →
      ∀ E : Set (ArrayPair m), fraction n (fun u => lowWings m u ∈ E) ≤
        B * ((pairLaw (originalTilt n) m).real E + shortCost n) := by
  let a := 8/sideCut
  have ep := cut_pos
  have ah : 1 ≤ a := by apply (le_div_iff₀ ep).mpr; linarith [cut_le_one]
  let C := 1 + reservationConstant 1 * a^2
  have C1 : 1 ≤ C := by unfold C; have := reservationConstant_pos 1; nlinarith
  let c := normalizerPrice/2
  have cp : 0 < c := half_pos SideCLT.normalizer_pos
  refine ⟨C/c,div_pos (zero_lt_one.trans_le C1) cp,?_⟩
  filter_upwards [temperature_large.eventually_ge_atTop a,eventually_ge_atTop 1,
    original_exact_size_price.eventually (lt_mem_nhds (half_lt_self SideCLT.normalizer_pos))]
    with n ha hn hlow
  intro m hm E
  let M := temperature n
  let q := originalTilt n
  let N := ⌊sideCut*M/4⌋₊
  let p := (pairLaw q m).real E
  have hp : 0 ≤ p := measureReal_nonneg
  have P : 0 < M := temperature_pos _
  have eight : 8 ≤ sideCut*M := ((div_le_iff₀ ep).mp ha).trans_eq (mul_comm M sideCut)
  have L : (N:ℝ) ≤ sideCut*M/4 := Nat.floor_le (by positivity)
  have lo : sideCut*M/8 ≤ (N:ℝ) := by
    have hh : sideCut*M/4 < (N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have np : 0 < (N:ℝ) := by linarith
  let r := exp (-(continuumArea b/4)*M)
  let W := reservationConstant 1 / ((N:ℝ)*sqrt N)
  have wp : 0 < W := div_pos (reservationConstant_pos _) (by positivity)
  have rp : 0 < r := exp_pos _
  have hw : originalScale n * W ≤ C := by
    have ma : M ≤ a*(N:ℝ) := by
      unfold a
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ ep).mpr
      linarith
    have ms : sqrt M ≤ a*sqrt (N:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,Real.sq_sqrt np.le]
      exact ⟨mul_nonneg (zero_le_one.trans ah) (Real.sqrt_nonneg _),
        ma.trans (mul_le_mul_of_nonneg_right (by nlinarith) np.le)⟩
    unfold W C
    rw [← mul_div_assoc]
    apply le_add_of_nonneg_of_le zero_le_one
    apply (div_le_iff₀ (by positivity)).mpr
    change M * sqrt M * _ ≤ _
    have hl := mul_le_mul ma ms (sqrt_nonneg _) (mul_nonneg (zero_le_one.trans ah) np.le)
    nlinarith only [mul_le_mul_of_nonneg_right hl (reservationConstant_pos 1).le]
  let H (u : DurfeeCode) := lowWings m u ∈ E
  have he : (boltzLaw q).real (selected n H) ≤ W*p + r := by
    apply side_transfer
    intro d
    by_cases hd : (d:ℝ) ≤ sideCut*M
    · apply le_add_of_nonneg_of_le (by positivity)
      apply le_trans _ (low_fibre_exp n d hn hd)
      exact measureReal_mono (fun _ hz => hz.2)
    have hfit : ((m+2*N:ℕ):ℝ) ≤ sideCut*M := by push_cast; change _ ≤ sideCut*M/2 at hm; linarith
    have hf : m+2*N ≤ d := by exact_mod_cast hfit.trans (le_of_not_ge hd)
    have hl := hfit.trans ((mul_le_mul_of_nonneg_right cut_le_one P.le).trans_eq (one_mul M))
    exact (prefix_cap M P m d N (by exact_mod_cast np) hf hl n E).trans (le_add_of_nonneg_right rp.le)
  rw [selected_mass] at he
  have h0 : 0 ≤ fraction n H := div_nonneg (sum_nonneg fun _ _ => yes_nonneg _) (partCount_pos _).le
  change c < originalScale n * (boltzLaw q).real (atArea n) at hlow
  change fraction n H ≤ C/c * (p + originalScale n * r)
  rw [div_mul_eq_mul_div,le_div_iff₀ cp]
  have hs := scale_pos_of_integer n
  apply (mul_le_mul_of_nonneg_left hlow.le h0).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left he hs.le).trans
  linear_combination p * hw + originalScale n * r * C1

#print axioms low_array_transfer
end KiwiLean.R007.Switch.Low
